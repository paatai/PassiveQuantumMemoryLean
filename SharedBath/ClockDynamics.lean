import SharedBath.Checks
import SharedBath.ClockPath
import SharedBath.ClockTransfer

/-!
# The dynamics of the clock model on typical syndromes

Fix a branch `b` and a typical syndrome `s`. The matrices `column x` describe the memory and the
bath after `x` steps of the clock: the operator `pathOp x` has been applied to the states with the
syndrome `s`, the clock is at `x`, and the register has the value `pathRegister x`. The energy of
the memory, the energy of the register and the coupling to the pins add up to `|s|` at every
position of the clock. Hence the Hamiltonian acts on the columns as `|s|` plus a multiple of the
matrix of perfect transfer (`hamiltonian_mul_column`), and the evolution up to the time `Y.time`
moves the clock from `x` to `len - x`. If the clock starts in the first idle interval, then it
arrives in the second one, and the branch operator has been applied to the memory
(`ClockData.evolution_mul_initial`).
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix

namespace ClockDynamics

open ClockPath

/-! ## Products with matrix units -/

section Single

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The product of a matrix with a matrix unit has one nonzero column. -/
lemma mul_single_apply (A : Matrix B B ℂ) (y y₀ i j : B) :
    (A * Matrix.single y y₀ (1 : ℂ)) i j = if j = y₀ then A i y else 0 := by
  split_ifs with h
  · rw [h, Matrix.mul_single_apply_same, mul_one]
  · exact Matrix.mul_single_apply_of_ne (c := (1 : ℂ)) y y₀ i j h A

/-- A matrix maps a basis vector to the basis vector given by its column. -/
lemma mul_single_eq {A : Matrix B B ℂ} {y y' : B} (h : ∀ i, A i y = if i = y' then 1 else 0)
    (y₀ : B) : A * Matrix.single y y₀ (1 : ℂ) = Matrix.single y' y₀ 1 := by
  ext i j
  rw [mul_single_apply, h, Matrix.single_apply, ← ite_and]
  exact ite_congr (propext ⟨fun h1 => ⟨h1.2.symm, h1.1.symm⟩, fun h1 => ⟨h1.2.symm, h1.1.symm⟩⟩)
    (fun _ => rfl) fun _ => rfl

/-- A matrix maps a basis vector to zero if its column vanishes. -/
lemma mul_single_eq_zero {A : Matrix B B ℂ} {y : B} (h : ∀ i, A i y = 0) (y₀ : B) :
    A * Matrix.single y y₀ (1 : ℂ) = 0 := by
  ext i j
  rw [mul_single_apply, h, ite_self]
  rfl

/-- A basis vector is an eigenvector of a diagonal matrix. -/
lemma diagonal_mul_single (d : B → ℂ) (y y₀ : B) :
    Matrix.diagonal d * Matrix.single y y₀ (1 : ℂ) = d y • Matrix.single y y₀ 1 := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [h.1]
  · rw [mul_zero, mul_zero]

end Single

variable {k : ℕ} (Y : ClockData k) (b : Bool × Bool) (s : Finset (Check k)) (y₀ : Y.Bath)

/-! ## The states along the path -/

/-- The state of the bath after `x` steps. -/
def pathBath (x : Fin (Y.len + 1)) : Y.Bath := (b, x, (pathRegister Y b s x.val : ZMod _))

/-- The memory with the initial syndrome `s` and the bath after `x` steps, as an operator that maps
the state `y₀` of the bath to `pathBath x`. -/
def column (x : Fin (Y.len + 1)) : Matrix (Spins k × Y.Bath) (Spins k × Y.Bath) ℂ :=
  (pathOp Y b x.val * Psyn k (boolSyndrome s)) ⊗ₖ Matrix.single (pathBath Y b s x) y₀ (1 : ℂ)

/-- The energy of the memory after `x` steps. -/
lemma H0_mul_column (x : Fin (Y.len + 1)) :
    (H0 k ⊗ₖ (1 : Matrix Y.Bath Y.Bath ℂ)) * column Y b s y₀ x =
      ((pathSyndrome Y b s x.val).card : ℂ) • column Y b s y₀ x := by
  have h : (Finset.univ.filter fun j => boolSyndrome (pathSyndrome Y b s x.val) j = true) =
      pathSyndrome Y b s x.val := by
    ext j
    rw [Finset.mem_filter, boolSyndrome, decide_eq_true_iff]
    exact and_iff_right (Finset.mem_univ j)
  rw [column, ← Matrix.mul_kronecker_mul, one_mul, pathOp_mul_Psyn, ← mul_assoc, H0_mul_Psyn, h,
    smul_mul_assoc, Matrix.smul_kronecker]

/-- The energy of the bath after `x` steps. -/
lemma HB_mul_column (hκ : Y.κ ≤ Y.ramp) {s : Finset (Check k)} (hs : Y.Typical s)
    (x : Fin (Y.len + 1)) :
    ((1 : Matrix (Spins k) (Spins k) ℂ) ⊗ₖ Y.HB) * column Y b s y₀ x =
      ((pathRegister Y b s x.val : ℂ) / Y.κ) • column Y b s y₀ x := by
  rw [column, ← Matrix.mul_kronecker_mul, one_mul, ClockData.HB, diagonal_mul_single, pathBath,
    energy_path Y b hκ hs, Matrix.kronecker_smul]
  congr 1
  push_cast
  rfl

/-- The position of a ramp step among all steps. -/
def rampStep (p : Fin Y.ramp) : Fin Y.len :=
  ⟨Y.idle + p.val, by have := p.isLt; simp only [ClockData.len]; omega⟩

/-- The coupling to a pin after `x` steps. -/
lemma rampTerm_mul_column (p : Fin Y.ramp) (x : Fin (Y.len + 1)) :
    Y.rampTerm p * column Y b s y₀ x =
      (-(1 / Y.κ : ℂ) *
        (if (rampStep Y p).val < x.val then Y.pinValue (rampStep Y p) s else 0 : ℤ)) •
          column Y b s y₀ x := by
  have h1 : pauli (pinChain (Y.site (rampStep Y p)) rampSlot) *
      (pathOp Y b x.val * Psyn k (boolSyndrome s)) =
        (Y.pinValue (rampStep Y p) s : ℂ) • (pathOp Y b x.val * Psyn k (boolSyndrome s)) := by
    rw [pathOp_mul_Psyn, ← mul_assoc, pauli_pinChain_mul_Psyn (Y.site_free _), smul_mul_assoc,
      ← pinValue_pathSyndrome Y b s _ x.val, ClockData.pinValue]
    congr 1
    split_ifs <;> simp
  have h2 : Y.rampTerm p = (-(1 / Y.κ : ℝ) : ℂ) •
      (pauli (pinChain (Y.site (rampStep Y p)) rampSlot) ⊗ₖ
        Matrix.diagonal fun y : Y.Bath => if (rampStep Y p).val < y.2.1.val then 1 else 0) := rfl
  rw [h2, column, smul_mul_assoc, ← Matrix.mul_kronecker_mul, h1, diagonal_mul_single,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul]
  congr 1
  rw [pathBath]
  dsimp only
  split_ifs <;> push_cast <;> ring

/-- The energy supplied by the pins, as a sum over the ramp steps. -/
lemma sum_rampStep (x : ℕ) :
    ∑ p, (if (rampStep Y p).val < x then Y.pinValue (rampStep Y p) s else 0) = rampSum Y s x := by
  rw [rampSum, ← Finset.filter_filter, Finset.sum_filter (fun y : Fin Y.len => y.val < x)]
  refine Finset.sum_bij (fun p _ => rampStep Y p) (fun p _ => ?_) (fun p _ p' _ h => ?_)
    (fun y hy => ?_) fun p _ => rfl
  · have := p.isLt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [rampStep]
    omega
  · have h1 : Y.idle + p.val = Y.idle + p'.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · have h1 := (Finset.mem_filter.1 hy).2
    exact ⟨⟨y.val - Y.idle, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only [rampStep]; omega)⟩

/-- The sum of the couplings to the pins after `x` steps. -/
lemma sum_rampTerm_mul_column (x : Fin (Y.len + 1)) :
    ∑ p, Y.rampTerm p * column Y b s y₀ x =
      (-(1 / Y.κ : ℂ) * (rampSum Y s x.val : ℂ)) • column Y b s y₀ x := by
  simp_rw [rampTerm_mul_column]
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← sum_rampStep]
  push_cast
  rfl

/-! ## The steps -/

/-- The action of a step on the bath, if the register changes by `a`. -/
def hopBath (z : Fin Y.len) (a : ℤ) : Matrix Y.Bath Y.Bath ℂ := fun y y' =>
  if y.1 = b ∧ y'.1 = b ∧ y.2.1 = z.succ ∧ y'.2.1 = z.castSucc then
    ClockData.shiftMatrix (2 * Y.bound + 1) a y.2.2 y'.2.2 else 0

/-- A step is a sum over the syndromes of the memory. -/
lemma hop_eq (z : Fin Y.len) : Y.hop z b =
    ∑ t : Finset (Check k), (pauli (Y.stepChain z b) * Psyn k (boolSyndrome t)) ⊗ₖ
      hopBath Y b z (Y.stepShift z b t) := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [ClockData.hop, ClockData.stepOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, hopBath]
  split_ifs
  · rfl
  · simp

/-- A step moves the clock forward and shifts the register. -/
lemma hopBath_mul_single (z : Fin Y.len) (a : ℤ) (E : ZMod (2 * Y.bound + 1)) :
    hopBath Y b z a * Matrix.single (b, z.castSucc, E) y₀ (1 : ℂ) =
      Matrix.single (b, z.succ, E + (a : ZMod (2 * Y.bound + 1))) y₀ 1 := by
  refine mul_single_eq (fun i => ?_) y₀
  obtain ⟨b', x, E'⟩ := i
  simp only [hopBath, ClockData.shiftMatrix, Prod.mk.injEq, true_and, and_true]
  rw [← ite_and]
  simp only [and_assoc]

/-- The adjoint of a step moves the clock back and restores the register. -/
lemma conjTranspose_hopBath_mul_single (z : Fin Y.len) (a : ℤ) (E : ZMod (2 * Y.bound + 1)) :
    (hopBath Y b z a)ᴴ * Matrix.single (b, z.succ, E + (a : ZMod (2 * Y.bound + 1))) y₀ (1 : ℂ) =
      Matrix.single (b, z.castSucc, E) y₀ 1 := by
  refine mul_single_eq (fun i => ?_) y₀
  obtain ⟨b', x, E'⟩ := i
  rw [Matrix.conjTranspose_apply]
  simp only [hopBath, ClockData.shiftMatrix, Prod.mk.injEq, true_and, add_left_inj]
  rw [← ite_and, apply_ite star, star_one, star_zero]
  exact ite_congr (propext ⟨fun h => ⟨h.1.1, h.1.2, h.2.symm⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.symm⟩⟩) (fun _ => rfl) fun _ => rfl

/-- A step acts only on its own clock position and branch. -/
lemma hopBath_mul_single_eq_zero {z : Fin Y.len} {b' : Bool × Bool} {y : Y.Bath}
    (h : ¬ (z.castSucc = y.2.1 ∧ b' = y.1)) (a : ℤ) :
    hopBath Y b' z a * Matrix.single y y₀ (1 : ℂ) = 0 := by
  refine mul_single_eq_zero (fun i => ?_) y₀
  exact ite_eq_right fun h1 => h ⟨h1.2.2.2.symm, h1.2.1.symm⟩

/-- The adjoint of a step acts only on the clock position behind the step and on its branch. -/
lemma conjTranspose_hopBath_mul_single_eq_zero {z : Fin Y.len} {b' : Bool × Bool} {y : Y.Bath}
    (h : ¬ (z.succ = y.2.1 ∧ b' = y.1)) (a : ℤ) :
    (hopBath Y b' z a)ᴴ * Matrix.single y y₀ (1 : ℂ) = 0 := by
  refine mul_single_eq_zero (fun i => ?_) y₀
  rw [Matrix.conjTranspose_apply, hopBath, ite_eq_right fun h1 => h ⟨h1.2.2.1.symm, h1.1.symm⟩,
    star_zero]

/-- The projections onto different syndromes are orthogonal. -/
lemma Psyn_mul_Psyn_of_ne {t t' : Finset (Check k)} (h : t ≠ t') :
    Psyn k (boolSyndrome t) * Psyn k (boolSyndrome t') = 0 := by
  rw [Psyn_mul_Psyn]
  refine ite_eq_right fun h1 => h ?_
  ext j
  exact decide_eq_decide.1 (congrFun h1 j)

/-- The projection onto a syndrome is idempotent. -/
lemma Psyn_mul_self (t : Finset (Check k)) :
    Psyn k (boolSyndrome t) * Psyn k (boolSyndrome t) = Psyn k (boolSyndrome t) := by
  rw [Psyn_mul_Psyn, ite_eq_left rfl]

/-- The state of the bath after one more step. -/
lemma pathBath_succ (z : Fin Y.len) : pathBath Y b s z.succ =
    (b, z.succ, (pathRegister Y b s z.val : ZMod (2 * Y.bound + 1)) +
      (Y.stepShift z b (pathSyndrome Y b s z.val) : ZMod (2 * Y.bound + 1))) := by
  rw [pathBath, Fin.val_succ, pathRegister_succ, Int.cast_add]

/-- A step maps the column of its clock position to the next column. -/
lemma hop_mul_column_castSucc (z : Fin Y.len) :
    Y.hop z b * column Y b s y₀ z.castSucc = column Y b s y₀ z.succ := by
  have h1 : pathBath Y b s z.castSucc =
      (b, z.castSucc, (pathRegister Y b s z.val : ZMod (2 * Y.bound + 1))) := rfl
  rw [hop_eq, Finset.sum_mul, Finset.sum_eq_single (pathSyndrome Y b s z.val)]
  · rw [column, column, ← Matrix.mul_kronecker_mul, h1, hopBath_mul_single, ← pathBath_succ,
      Fin.val_castSucc, Fin.val_succ, pathOp_succ, pathOp_mul_Psyn, mul_assoc,
      ← mul_assoc (Psyn k _), Psyn_mul_self, ← pathOp_mul_Psyn, mul_assoc]
  · intro t _ ht
    rw [column, ← Matrix.mul_kronecker_mul, Fin.val_castSucc, pathOp_mul_Psyn, mul_assoc,
      ← mul_assoc (Psyn k _), Psyn_mul_Psyn_of_ne ht, zero_mul, mul_zero, Matrix.zero_kronecker]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The adjoint of a step maps the column behind the step to the previous column. -/
lemma conjTranspose_hop_mul_column_succ (z : Fin Y.len) :
    (Y.hop z b)ᴴ * column Y b s y₀ z.succ = column Y b s y₀ z.castSucc := by
  have h1 : pathBath Y b s z.castSucc =
      (b, z.castSucc, (pathRegister Y b s z.val : ZMod (2 * Y.bound + 1))) := rfl
  have h2 : ∀ t : Finset (Check k), (pauli (Y.stepChain z b) * Psyn k (boolSyndrome t))ᴴ *
      (pathOp Y b z.succ.val * Psyn k (boolSyndrome s)) =
      Psyn k (boolSyndrome t) * Psyn k (boolSyndrome (pathSyndrome Y b s z.val)) *
        pathOp Y b z.val := by
    intro t
    rw [Fin.val_succ, pathOp_succ, Matrix.conjTranspose_mul, (Psyn_isHermitian k _).eq, mul_assoc,
      mul_assoc (pauli _), ← mul_assoc (pauli _)ᴴ, pauli_conjTranspose_mul_self, one_mul,
      pathOp_mul_Psyn, mul_assoc]
  rw [hop_eq, Matrix.conjTranspose_sum, Finset.sum_mul,
    Finset.sum_eq_single (pathSyndrome Y b s z.val)]
  · rw [column, column, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h2,
      pathBath_succ, conjTranspose_hopBath_mul_single, ← h1, Psyn_mul_self, ← pathOp_mul_Psyn,
      Fin.val_castSucc]
  · intro t _ ht
    rw [column, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h2,
      Psyn_mul_Psyn_of_ne ht, zero_mul, Matrix.zero_kronecker]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The action of a step on the columns. -/
lemma hop_mul_column (z : Fin Y.len) (b' : Bool × Bool) (x : Fin (Y.len + 1)) :
    Y.hop z b' * column Y b s y₀ x =
      if b' = b then (if z.castSucc = x then column Y b s y₀ z.succ else 0) else 0 := by
  rw [← ite_and]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact hop_mul_column_castSucc Y b' s y₀ z
  · rw [hop_eq, Finset.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [column, ← Matrix.mul_kronecker_mul, hopBath_mul_single_eq_zero, Matrix.kronecker_zero]
    exact fun h1 => h ⟨h1.2, h1.1⟩

/-- The action of the adjoint of a step on the columns. -/
lemma conjTranspose_hop_mul_column (z : Fin Y.len) (b' : Bool × Bool) (x : Fin (Y.len + 1)) :
    (Y.hop z b')ᴴ * column Y b s y₀ x =
      if b' = b then (if z.succ = x then column Y b s y₀ z.castSucc else 0) else 0 := by
  rw [← ite_and]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact conjTranspose_hop_mul_column_succ Y b' s y₀ z
  · rw [hop_eq, Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [column, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      conjTranspose_hopBath_mul_single_eq_zero, Matrix.kronecker_zero]
    exact fun h1 => h ⟨h1.2, h1.1⟩

/-- The steps act on the columns as a multiple of the matrix of perfect transfer. -/
lemma sum_hop_mul_column (x : Fin (Y.len + 1)) :
    ∑ a : Fin Y.len × (Bool × Bool),
        ((Y.amplitude a.1 : ℂ) • (Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ)) * column Y b s y₀ x =
      ((1 / (Y.κ * Y.len) : ℝ) : ℂ) • ∑ x', transferMatrix Y.len x' x • column Y b s y₀ x' := by
  rw [ClockTransfer.sum_transferMatrix_smul, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : ∀ b' : Bool × Bool,
      ((Y.amplitude z : ℂ) • (Y.hop z b' + (Y.hop z b')ᴴ)) * column Y b s y₀ x =
        if b' = b then (Y.amplitude z : ℂ) •
          ((if z.castSucc = x then column Y b s y₀ z.succ else 0) +
            if z.succ = x then column Y b s y₀ z.castSucc else 0) else 0 := by
    intro b'
    rw [smul_mul_assoc, add_mul, hop_mul_column, conjTranspose_hop_mul_column]
    split_ifs <;> simp
  dsimp only
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b), smul_smul]
  congr 1
  rw [ClockData.amplitude, ← Complex.ofReal_mul]
  congr 1
  ring

/-! ## The Hamiltonian on the invariant subspace -/

/-- The Hamiltonian acts on the columns as `|s|` plus a multiple of the matrix of perfect
transfer. -/
theorem hamiltonian_mul_column (hκ : Y.κ ≤ Y.ramp) {s : Finset (Check k)} (hs : Y.Typical s)
    (x : Fin (Y.len + 1)) :
    Y.hamiltonian * column Y b s y₀ x = ((s.card : ℝ) : ℂ) • column Y b s y₀ x +
      ((1 / (Y.κ * Y.len) : ℝ) : ℂ) • ∑ x', transferMatrix Y.len x' x • column Y b s y₀ x' := by
  have hx : x.val ≤ Y.len := Nat.lt_succ_iff.1 x.isLt
  have hκ' : (Y.κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Y.κ_pos.ne'
  have hV : (∑ a, Y.V a) * column Y b s y₀ x =
      ((1 / (Y.κ * Y.len) : ℝ) : ℂ) • ∑ x', transferMatrix Y.len x' x • column Y b s y₀ x' +
        (-(1 / Y.κ : ℂ) * (rampSum Y s x.val : ℂ)) • column Y b s y₀ x := by
    rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul, Finset.sum_mul, ← sum_hop_mul_column,
      ← sum_rampTerm_mul_column]
    rfl
  have hE : ((pathSyndrome Y b s x.val).card : ℂ) + (pathRegister Y b s x.val : ℂ) / Y.κ +
      -(1 / Y.κ : ℂ) * (rampSum Y s x.val : ℂ) = ((s.card : ℝ) : ℂ) := by
    rw [pathRegister_eq Y b s hx]
    push_cast
    field_simp
    ring
  rw [ClockData.hamiltonian, add_mul, add_mul, H0_mul_column, HB_mul_column Y b y₀ hκ hs, hV, ← hE,
    add_smul, add_smul]
  abel

end ClockDynamics

open ClockDynamics ClockPath in
/-- The dynamics on typical syndromes: if the clock starts in the first idle interval, then at the
time `Y.time` the branch operator has been applied to the memory, up to a phase, and the bath is in
a definite basis state. -/
theorem ClockData.evolution_mul_initial {k : ℕ} (Y : ClockData k) (hκ : Y.κ ≤ Y.ramp)
    {s : Finset (Check k)} (hs : Y.Typical s) (p : (Bool × Bool) × Fin (Y.idle + 1)) :
    ∃ (θ : ℂ) (y : Y.Bath), ‖θ‖ = 1 ∧
      evolution Y.hamiltonian Y.time *
          (Psyn k (boolSyndrome s) ⊗ₖ Matrix.single (Y.initial p) (Y.initial p) (1 : ℂ)) =
        θ • ((branchOp k p.1 * Psyn k (boolSyndrome s)) ⊗ₖ
          Matrix.single y (Y.initial p) (1 : ℂ)) := by
  obtain ⟨b, x₀⟩ := p
  have hx₀ : x₀.val ≤ Y.idle := Nat.lt_succ_iff.1 x₀.isLt
  have hlen : x₀.val ≤ Y.len := by simp only [ClockData.len]; omega
  set y₀ : Y.Bath := Y.initial (b, x₀)
  let x : Fin (Y.len + 1) := ⟨x₀.val, Nat.lt_succ_iff.2 hlen⟩
  have hrev : x.rev.val = Y.len - x₀.val := by
    rw [Fin.val_rev]
    exact Nat.add_sub_add_right _ _ _
  have ht : Y.time * (1 / (Y.κ * Y.len) : ℝ) = Real.pi / 2 := by
    have h1 : (Y.κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.κ_pos.ne'
    have h2 : (Y.len : ℝ) ≠ 0 := by
      have := Y.κ_pos
      refine Nat.cast_ne_zero.2 ?_
      simp only [ClockData.len]
      omega
    rw [ClockData.time]
    field_simp
  have h := ClockTransfer.evolution_mul_eq (hamiltonian_mul_column Y b y₀ hκ hs) ht x
  obtain ⟨η, hη, h1⟩ := exists_pathOp_of_le Y b s hx₀
  obtain ⟨η', hη', h2⟩ := exists_pathOp_of_ge Y b s (x := x.rev.val)
    (by rw [hrev]; simp only [ClockData.len]; omega) (by rw [hrev]; exact Nat.sub_le _ _)
  have hreg : pathRegister Y b s x₀.val = 0 := by
    have h3 := allowed_pathRegister Y b hs hlen
    rwa [ClockData.Allowed, ite_eq_left hx₀] at h3
  have hbath : pathBath Y b s x = y₀ := by
    have h3 : pathBath Y b s x = (b, x, (pathRegister Y b s x₀.val : ZMod _)) := rfl
    rw [h3, hreg, Int.cast_zero]
    rfl
  have h3 : column Y b s y₀ x = η • (Psyn k (boolSyndrome s) ⊗ₖ Matrix.single y₀ y₀ (1 : ℂ)) := by
    rw [column, hbath, ← Matrix.smul_kronecker]
    exact congrArg (· ⊗ₖ _) h1
  have h4 : column Y b s y₀ x.rev = η' • ((branchOp k b * Psyn k (boolSyndrome s)) ⊗ₖ
      Matrix.single (pathBath Y b s x.rev) y₀ (1 : ℂ)) := by
    rw [column, h2, Matrix.smul_kronecker]
  have hηη : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hn : ∀ z : ℂ, z = 1 ∨ z = -1 → ‖z‖ = 1 := by
    rintro z (rfl | rfl) <;> simp
  rw [h3, h4, mul_smul_comm] at h
  have h5 := congrArg (fun M => η • M) h
  simp only [smul_smul, hηη, one_smul] at h5
  refine ⟨_, _, ?_, h5⟩
  rw [norm_mul, norm_mul, norm_mul, hn η hη, hn η' hη', norm_pow, norm_neg, Complex.norm_I,
    one_pow, Complex.norm_exp]
  simp

end SharedBath
