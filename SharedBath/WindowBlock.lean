import SharedBath.WindowModel
import SharedBath.WindowNorms

/-!
# The diagonal block of the heat kernel for a short time

Let `u = syn g` and `v = u \ q`. Conjugation with `U g` maps the range of `D v` to the space where
no check of `v` is violated. There the conjugated Hamiltonian is larger than the Hamiltonian with
the signs of `g` by at least `|u| - 2 |q|`. This gives a bound for the block
`D v * exp (-ε H) * D v`, with an error factor `‖corr M g ε‖ = 1 + o(ε)`.
-/

noncomputable section

namespace SharedBath.Window

open scoped Matrix symmDiff Matrix.Norms.L2Operator Topology
open Filter

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype Λ]

theorem exp_neg_smul_mul_exp_smul (z : ℂ) (X : Matrix n n ℂ) :
    NormedSpace.exp (-z • X) * NormedSpace.exp (z • X) = 1 := by
  have hc : Commute (-z • X) (z • X) := ((Commute.refl X).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

theorem hasDerivAt_exp_smul (X : Matrix n n ℂ) :
    HasDerivAt (fun z : ℂ => NormedSpace.exp (z • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const X (0 : ℂ)
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

theorem hasDerivAt_exp_neg_smul (X : Matrix n n ℂ) :
    HasDerivAt (fun z : ℂ => NormedSpace.exp (-z • X)) (-X) 0 := by
  have h := hasDerivAt_exp_smul (-X)
  simpa only [smul_neg, neg_smul] using h

/-- A differentiable function of a complex parameter agrees with its linear approximation up to an
error that is small compared with the parameter. -/
theorem eventually_norm_sub_le {f : ℂ → Matrix n n ℂ} {f' : Matrix n n ℂ}
    (hf : HasDerivAt f f' 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖f ε - f 0 - (ε : ℂ) • f'‖ ≤ η * ε := by
  have h1 := (hasDerivAt_iff_isLittleO.1 hf).def hη
  have h2 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using Complex.continuous_ofReal.tendsto (0 : ℝ))
  filter_upwards [h2.eventually h1, self_mem_nhdsWithin] with ε h3 h4
  simpa [abs_of_pos (Set.mem_Ioi.1 h4)] using h3

/-- The change of the number of violated checks when the checks in `u` are flipped. -/
def excess (u s : Finset I) : ℝ := (s ∆ u).card - s.card

omit [Fintype I] in
/-- If all checks of `u \ q` are violated after the flip, then at most `|q|` checks of `u` were
violated before, so that the flip creates at least `|u| - 2 |q|` violated checks. -/
theorem le_excess {u q s : Finset I} (h : u \ q ⊆ s ∆ u) :
    (u.card : ℝ) - 2 * q.card ≤ excess u s := by
  have h1 : (s ∆ u).card = (s \ u).card + (u \ s).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := Finset.card_sdiff_add_card_inter s u
  have h3 := Finset.card_sdiff_add_card_inter u s
  have h4 : u ∩ s ⊆ q := fun j hj => by
    by_contra hq
    have h5 := h (Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hj).1, hq⟩)
    simp [Finset.mem_symmDiff, (Finset.mem_inter.1 hj).1, (Finset.mem_inter.1 hj).2] at h5
  have h5 := Finset.card_le_card h4
  rw [Finset.inter_comm] at h2
  have h6 : (s ∆ u).card + 2 * (u ∩ s).card = s.card + u.card := by omega
  have h7 : ((s ∆ u).card : ℝ) + 2 * (u ∩ s).card = s.card + u.card := by exact_mod_cast h6
  have h8 : ((u ∩ s).card : ℝ) ≤ q.card := by exact_mod_cast h5
  rw [excess]
  linarith

variable (M : SyndromeModel n I Λ Γ)

/-- Half of the weight that is created by flipping the checks in `u`. -/
def halfWeight (u : Finset I) (z : ℂ) : Matrix n n ℂ :=
  fn M fun s => Complex.exp (-z * (excess u s / 2 : ℝ))

omit [Fintype Λ] in
theorem halfWeight_mul (u : Finset I) (z : ℂ) : halfWeight M u z * halfWeight M u (-z) = 1 := by
  rw [halfWeight, halfWeight, fn_mul, ← fn_one M]
  congr 1
  funext s
  rw [← Complex.exp_add, neg_neg, ← add_mul, neg_add_cancel, zero_mul, Complex.exp_zero]

omit [Fintype Λ] in
theorem halfWeight_zero (u : Finset I) : halfWeight M u 0 = 1 := by
  rw [halfWeight, ← fn_one M]
  simp

omit [Fintype Λ] in
theorem hasDerivAt_halfWeight_neg (u : Finset I) :
    HasDerivAt (fun z => halfWeight M u (-z)) (fn M fun s => ((excess u s / 2 : ℝ) : ℂ)) 0 := by
  refine HasDerivAt.fun_sum fun s _ => HasDerivAt.smul_const ?_ (M.P s)
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((excess u s / 2 : ℝ) : ℂ)).cexp
  simpa using h

/-- The error factor in the bound for the diagonal block. -/
def corr (g : Γ) (z : ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (z • (scale M (M.sgn g)).H) * halfWeight M (M.syn g) (-z) *
    NormedSpace.exp (-z • ((scale M (M.sgn g)).H + fn M fun s => (excess (M.syn g) s : ℂ))) *
      halfWeight M (M.syn g) (-z)

theorem corr_zero (g : Γ) : corr M g 0 = 1 := by
  simp [corr, halfWeight_zero]

/-- The error factor is constant to first order. -/
theorem hasDerivAt_corr (g : Γ) : HasDerivAt (corr M g) 0 0 := by
  have h1 := hasDerivAt_exp_smul (scale M (M.sgn g)).H
  have h2 := hasDerivAt_halfWeight_neg M (M.syn g)
  have h3 := hasDerivAt_exp_neg_smul
    ((scale M (M.sgn g)).H + fn M fun s => (excess (M.syn g) s : ℂ))
  have h := ((h1.mul h2).mul h3).mul h2
  have h4 : ((fn M fun s => ((excess (M.syn g) s / 2 : ℝ) : ℂ)) +
      fn M fun s => ((excess (M.syn g) s / 2 : ℝ) : ℂ)) =
        fn M fun s => (excess (M.syn g) s : ℂ) := by
    rw [fn_add]
    congr 1
    funext s
    rw [← Complex.ofReal_add, add_halves]
  refine h.congr_deriv ?_
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, halfWeight_zero, one_mul, mul_one,
    Pi.mul_apply]
  rw [← h4]
  abel

theorem eventually_norm_corr_le (g : Γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖corr M g ε‖ ≤ 1 + η * ε := by
  filter_upwards [eventually_norm_sub_le (hasDerivAt_corr M g) hη] with ε h
  rw [smul_zero, sub_zero, corr_zero] at h
  calc ‖corr M g ε‖ = ‖1 + (corr M g ε - 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖corr M g ε - 1‖ := norm_add_le _ _
    _ ≤ 1 + η * ε := add_le_add norm_one_le h

/-- The heat kernel of the conjugated Hamiltonian, factorized into two half weights, the heat kernel
with the signs of `g`, and the error factor. -/
theorem exp_eq_corr (g : Γ) (z : ℂ) :
    NormedSpace.exp (-z • ((scale M (M.sgn g)).H + fn M fun s => (excess (M.syn g) s : ℂ))) =
      halfWeight M (M.syn g) z * NormedSpace.exp (-z • (scale M (M.sgn g)).H) * corr M g z *
        halfWeight M (M.syn g) z := by
  have h1 := halfWeight_mul M (M.syn g) z
  have h2 := halfWeight_mul M (M.syn g) (-z)
  have h3 := exp_neg_smul_mul_exp_smul z (scale M (M.sgn g)).H
  rw [neg_neg] at h2
  rw [corr]
  generalize NormedSpace.exp (-z • ((scale M (M.sgn g)).H +
    fn M fun s => (excess (M.syn g) s : ℂ))) = X at *
  generalize NormedSpace.exp (-z • (scale M (M.sgn g)).H) = Y at *
  generalize NormedSpace.exp (z • (scale M (M.sgn g)).H) = Y' at *
  generalize halfWeight M (M.syn g) z = E at *
  generalize halfWeight M (M.syn g) (-z) = E' at *
  calc X = (E * E') * X * (E' * E) := by rw [h1, h2, one_mul, mul_one]
    _ = E * (Y * Y') * E' * X * (E' * E) := by rw [h3, mul_one]
    _ = _ := by simp only [mul_assoc]

omit [Fintype Λ] in
/-- On the space where no check of `u \ q` is violated, the weight is small. -/
theorem norm_fn_mul_halfWeight_le {u q : Finset I} {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(fn M fun s => if u \ q ⊆ s ∆ u then 1 else 0) * halfWeight M u ε‖ ≤
      Real.exp (-ε * ((u.card - 2 * q.card) / 2)) := by
  rw [halfWeight, fn_mul]
  refine norm_fn_le M (Real.exp_pos _).le fun s => ?_
  split_ifs with h
  · rw [one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have := le_excess h
    nlinarith
  · simpa using (Real.exp_pos _).le

/-- The bound for the diagonal block of the heat kernel. -/
theorem schatten_diag_le (p : ℕ) (g : Γ) (q : Finset I) {ε : ℝ} (hε : 0 ≤ ε) :
    schatten p (M.D (M.syn g \ q) * NormedSpace.exp (-(ε : ℂ) • M.H) * M.D (M.syn g \ q)) ≤
      Real.exp (-ε * ((M.syn g).card - 2 * q.card)) * ‖corr M g ε‖ *
        schatten p (NormedSpace.exp (-(ε : ℂ) • (scale M (M.sgn g)).H)) := by
  set u := M.syn g with hu
  set D' := fn M fun s => if u \ q ⊆ s ∆ u then 1 else 0 with hD'
  set R := (scale M (M.sgn g)).H + fn M fun s => (excess u s : ℂ) with hR
  have hUU : (M.U g)ᴴ * M.U g = 1 := M.U_unitary g
  have hUU' : M.U g * (M.U g)ᴴ = 1 := mul_eq_one_comm.1 hUU
  have h1 : M.D (u \ q) * M.U g = M.U g * D' := by rw [D_eq, fn_mul_U]
  have h2 : (M.U g)ᴴ * M.D (u \ q) = D' * (M.U g)ᴴ := by
    calc (M.U g)ᴴ * M.D (u \ q) = (M.U g)ᴴ * (M.D (u \ q) * M.U g) * (M.U g)ᴴ := by
          rw [mul_assoc, mul_assoc, hUU', mul_one]
      _ = _ := by rw [h1, ← mul_assoc, hUU, one_mul]
  have h3 : M.H = M.U g * R * (M.U g)ᴴ := by
    have h := U_conj_H M g
    have h' : (scale M (M.sgn g)).H + (fn M fun s => ((s ∆ M.syn g).card - s.card : ℂ)) = R := by
      rw [hR]
      simp only [excess, Complex.ofReal_sub, Complex.ofReal_natCast, hu]
    rw [h'] at h
    rw [← h, mul_assoc, hUU', mul_one]
  have h4 : NormedSpace.exp (-(ε : ℂ) • M.H) =
      M.U g * NormedSpace.exp (-(ε : ℂ) • R) * (M.U g)ᴴ := by
    rw [← exp_unitary_conj hUU, mul_smul_comm, smul_mul_assoc, ← h3]
  have h5 : M.D (u \ q) * NormedSpace.exp (-(ε : ℂ) • M.H) * M.D (u \ q) =
      M.U g * (D' * halfWeight M u ε *
        (NormedSpace.exp (-(ε : ℂ) • (scale M (M.sgn g)).H) * corr M g ε *
          (D' * halfWeight M u ε))) * (M.U g)ᴴ := by
    have h6 : halfWeight M u ε * D' = D' * halfWeight M u ε := fn_comm M _ _
    calc M.D (u \ q) * NormedSpace.exp (-(ε : ℂ) • M.H) * M.D (u \ q) =
        (M.D (u \ q) * M.U g) * NormedSpace.exp (-(ε : ℂ) • R) * ((M.U g)ᴴ * M.D (u \ q)) := by
          rw [h4]
          simp only [mul_assoc]
      _ = M.U g * (D' * halfWeight M u ε *
            (NormedSpace.exp (-(ε : ℂ) • (scale M (M.sgn g)).H) * corr M g ε *
              (halfWeight M u ε * D'))) * (M.U g)ᴴ := by
          rw [h1, h2, hR, exp_eq_corr M g ε]
          simp only [mul_assoc, hu]
      _ = _ := by rw [h6]
  have hU1 : ‖M.U g‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (M.U g)
    rw [hUU] at h
    have h' := norm_one_le (n := n)
    rw [h] at h'
    nlinarith [norm_nonneg (M.U g)]
  have hU2 : ‖(M.U g)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hw := norm_fn_mul_halfWeight_le M (u := u) (q := q) hε
  rw [h5]
  set e := Real.exp (-ε * ((u.card - 2 * q.card) / 2)) with he
  set Y := NormedSpace.exp (-(ε : ℂ) • (scale M (M.sgn g)).H) with hY
  have he2 : Real.exp (-ε * (u.card - 2 * q.card)) = e * e := by
    rw [he, ← Real.exp_add]
    congr 1
    ring
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hY0 := schatten_nonneg p Y
  have hc0 := norm_nonneg (corr M g ε)
  calc schatten p (M.U g * (D' * halfWeight M u ε * (Y * corr M g ε *
        (D' * halfWeight M u ε))) * (M.U g)ᴴ)
      ≤ schatten p (D' * halfWeight M u ε * (Y * corr M g ε * (D' * halfWeight M u ε))) := by
        refine (schatten_mul_le_right p _ _).trans ?_
        refine (mul_le_of_le_one_right (schatten_nonneg _ _) hU2).trans ?_
        refine (schatten_mul_le_left p _ _).trans ?_
        exact mul_le_of_le_one_left (schatten_nonneg _ _) hU1
    _ ≤ e * (schatten p Y * ‖corr M g ε‖ * e) := by
        refine (schatten_mul_le_left p _ _).trans ?_
        refine mul_le_mul hw ?_ (schatten_nonneg _ _) he0
        refine (schatten_mul_le_right p _ _).trans ?_
        refine mul_le_mul ?_ hw (norm_nonneg _) (mul_nonneg hY0 hc0)
        exact schatten_mul_le_right p _ _
    _ = _ := by rw [he2]; ring

end SharedBath.Window
