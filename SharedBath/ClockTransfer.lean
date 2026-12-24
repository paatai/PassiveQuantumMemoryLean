import SharedBath.Bath
import SharedBath.PerfectTransfer

/-!
# Perfect transfer in an invariant subspace

Let `H` map each member of a family of matrices `v x` to a linear combination of the family, with
the coefficients in the column `x` of a small matrix `M`. Then `exp H` acts on the family through
`exp M` (`exp_mul_eq_sum`). If the small matrix is `e + c T`, where `T` is the matrix of perfect
transfer on the positions `0, …, l`, then the evolution up to the time `t` with `t c = π / 2` maps
`v x` to a phase times `v (l - x)` (`evolution_mul_eq`).
-/

noncomputable section

namespace SharedBath.ClockTransfer

open scoped Matrix.Norms.L2Operator

variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

/-- The powers of `H` act on the family through the powers of the small matrix. -/
lemma pow_mul_eq_sum {H : Matrix N N ℂ} {M : Matrix I I ℂ} {v : I → Matrix N N ℂ}
    (h : ∀ x, H * v x = ∑ x', M x' x • v x') (n : ℕ) (x : I) :
    H ^ n * v x = ∑ x', (M ^ n) x' x • v x' := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, Finset.sum_eq_single x]
    · rw [Matrix.one_apply_eq, one_smul]
    · intro x' _ hx'
      rw [Matrix.one_apply_ne hx', zero_smul]
    · exact fun hx => absurd (Finset.mem_univ x) hx
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    simp_rw [mul_smul_comm, h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pow_succ', Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun z _ => by rw [mul_comm]

/-- The exponential of `H` acts on the family through the exponential of the small matrix. -/
theorem exp_mul_eq_sum {H : Matrix N N ℂ} {M : Matrix I I ℂ} {v : I → Matrix N N ℂ}
    (h : ∀ x, H * v x = ∑ x', M x' x • v x') (x : I) :
    NormedSpace.exp H * v x = ∑ x', NormedSpace.exp M x' x • v x' := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • H ^ n) * v x)
      (NormedSpace.exp H * v x) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) H).mul_right (v x)
  have h2 : HasSum (fun n : ℕ => ∑ x', ((n.factorial : ℂ)⁻¹ • M ^ n) x' x • v x')
      (∑ x', NormedSpace.exp M x' x • v x') := by
    refine hasSum_sum fun x' _ => HasSum.smul_const ?_ (v x')
    exact Pi.hasSum.1 (Pi.hasSum.1 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M) x') x
  refine h1.unique ?_
  convert h2 using 2 with n
  rw [smul_mul_assoc, pow_mul_eq_sum h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x' _ => by rw [Matrix.smul_apply, smul_eq_mul, smul_smul]

/-- A scalar summand in the exponent gives a scalar factor. -/
lemma exp_smul_one_add (a : ℂ) (T : Matrix I I ℂ) :
    NormedSpace.exp (a • (1 : Matrix I I ℂ) + T) = Complex.exp a • NormedSpace.exp T := by
  have h : a • (1 : Matrix I I ℂ) = algebraMap ℂ (Matrix I I ℂ) a :=
    (Algebra.algebraMap_eq_smul_one a).symm
  rw [Matrix.exp_add_of_commute _ _ (h ▸ Algebra.commutes a T), h,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

/-- If `H` acts on the family `v` as `e + c T` with the matrix `T` of perfect transfer, then the
evolution up to the time `t` with `t c = π / 2` reverses the family, up to a phase. -/
theorem evolution_mul_eq {l : ℕ} {H : Matrix N N ℂ} {v : Fin (l + 1) → Matrix N N ℂ} {e c t : ℝ}
    (h : ∀ x, H * v x = (e : ℂ) • v x + (c : ℂ) • ∑ x', transferMatrix l x' x • v x')
    (ht : t * c = Real.pi / 2) (x : Fin (l + 1)) :
    evolution H t * v x =
      (Complex.exp (-(Complex.I * t) * e) * (-Complex.I) ^ l) • v x.rev := by
  set z : ℂ := -(Complex.I * t) with hz
  set M : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ :=
    (z * e) • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) +
      (-(Complex.I * (Real.pi / 2))) • transferMatrix l with hM
  have hzc : z * c = -(Complex.I * (Real.pi / 2)) := by
    have h1 : (t : ℂ) * c = Real.pi / 2 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) ht
    rw [hz, neg_mul, mul_assoc, h1]
  have hv : ∀ x, (z • H) * v x = ∑ x', M x' x • v x' := by
    intro x
    have h1 : ∑ x', ((1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) x' x) • v x' = v x := by
      rw [Finset.sum_eq_single x]
      · rw [Matrix.one_apply_eq, one_smul]
      · intro x' _ hx'
        rw [Matrix.one_apply_ne hx', zero_smul]
      · exact fun hx => absurd (Finset.mem_univ x) hx
    have h2 : ∀ x', M x' x • v x' =
        (z * e) • ((1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ) x' x) • v x' +
          (z * c) • transferMatrix l x' x • v x' := by
      intro x'
      rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, add_smul, smul_eq_mul,
        smul_eq_mul, mul_smul, mul_smul (-(Complex.I * (Real.pi / 2) : ℂ)), hzc]
    simp_rw [h2]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h1, smul_mul_assoc, h,
      smul_add, smul_smul, smul_smul]
  have hexp : NormedSpace.exp M = Complex.exp (z * e) • fun x y : Fin (l + 1) =>
      if x.val + y.val = l then (-Complex.I) ^ l else 0 := by
    rw [hM, exp_smul_one_add, exp_transferMatrix]
    rfl
  change NormedSpace.exp (z • H) * v x = _
  rw [exp_mul_eq_sum hv, hexp, Finset.sum_eq_single x.rev]
  · congr 1
    change Complex.exp (z * e) * (if x.rev.val + x.val = l then (-Complex.I) ^ l else 0) = _
    rw [ite_eq_left]
    rw [Fin.val_rev]
    have := x.isLt
    omega
  · intro x' _ hx'
    have h1 : ¬ x'.val + x.val = l := by
      intro h2
      refine hx' (Fin.ext ?_)
      rw [Fin.val_rev]
      omega
    change (Complex.exp (z * e) * (if x'.val + x.val = l then (-Complex.I) ^ l else 0)) • _ = _
    rw [ite_eq_right h1, mul_zero, zero_smul]
  · exact fun hx => absurd (Finset.mem_univ _) hx

/-- The matrix of perfect transfer is the sum of the hops between neighbouring positions. -/
theorem sum_transferMatrix_smul {l : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (v : Fin (l + 1) → W) (x : Fin (l + 1)) :
    ∑ x', transferMatrix l x' x • v x' =
      ∑ y : Fin l, (Real.sqrt ((y.val + 1) * (l - y.val)) : ℂ) •
        ((if y.castSucc = x then v y.succ else 0) + if y.succ = x then v y.castSucc else 0) := by
  have h : ∀ x', transferMatrix l x' x = ∑ y : Fin l, (Real.sqrt ((y.val + 1) * (l - y.val)) : ℂ) *
      ((if y.castSucc = x ∧ y.succ = x' then 1 else 0) +
        if y.succ = x ∧ y.castSucc = x' then 1 else 0) := by
    intro x'
    have hx := x.isLt
    have hx' := x'.isLt
    unfold transferMatrix
    split_ifs with h1 h2
    · rw [Finset.sum_eq_single ⟨x'.val, by omega⟩]
      · rw [ite_eq_right, ite_eq_left, zero_add, mul_one]
        · exact ⟨Fin.ext h1.symm, rfl⟩
        · rintro ⟨h3, -⟩
          have := congrArg Fin.val h3
          simp only [Fin.val_castSucc] at this
          omega
      · intro y _ hy
        rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
        · rintro ⟨-, h4⟩
          have h5 : y.val = x'.val := congrArg Fin.val h4
          exact hy (Fin.ext h5)
        · rintro ⟨h3, h4⟩
          have h5 := congrArg Fin.val h3
          have h6 := congrArg Fin.val h4
          simp only [Fin.val_castSucc, Fin.val_succ] at h5 h6
          omega
      · exact fun h3 => absurd (Finset.mem_univ _) h3
    · rw [Finset.sum_eq_single ⟨x.val, by omega⟩]
      · rw [ite_eq_left, ite_eq_right, add_zero, mul_one]
        · rintro ⟨h3, -⟩
          have := congrArg Fin.val h3
          simp only [Fin.val_succ] at this
          omega
        · exact ⟨rfl, Fin.ext h2.symm⟩
      · intro y _ hy
        rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
        · rintro ⟨h3, h4⟩
          have h5 := congrArg Fin.val h3
          have h6 := congrArg Fin.val h4
          simp only [Fin.val_castSucc, Fin.val_succ] at h5 h6
          omega
        · rintro ⟨h3, -⟩
          have h5 : y.val = x.val := congrArg Fin.val h3
          exact hy (Fin.ext h5)
      · exact fun h3 => absurd (Finset.mem_univ _) h3
    · refine (Finset.sum_eq_zero fun y _ => ?_).symm
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨h3, h4⟩
        have h5 := congrArg Fin.val h3
        have h6 := congrArg Fin.val h4
        simp only [Fin.val_castSucc, Fin.val_succ] at h5 h6
        omega
      · rintro ⟨h3, h4⟩
        have h5 := congrArg Fin.val h3
        have h6 := congrArg Fin.val h4
        simp only [Fin.val_castSucc, Fin.val_succ] at h5 h6
        omega
  simp_rw [h, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_smul]
  rw [← Finset.smul_sum]
  congr 1
  simp_rw [add_smul, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hy : y.castSucc = x
    · simp [hy]
    · simp [hy]
  · by_cases hy : y.succ = x
    · simp [hy]
    · simp [hy]

end SharedBath.ClockTransfer
