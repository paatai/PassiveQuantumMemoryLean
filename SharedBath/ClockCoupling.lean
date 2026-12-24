import SharedBath.ClockCouplingStep

/-!
# The clock model is a coupling of fixed range and incidence

Every term of the clock model acts on the spins near one site of the lattice, the first component of
`labelSlot`. This is the site of the slot on which the step acts, or the site of the pinned spin
that supplies the energy in a ramp step. The term is supported in the cube of side `37` around this
site.

Different steps of a branch act on different slots, since the slots of the qubits and the sites of
the steps are all different. Hence at most `4 q + 1` terms have the same site, where `q` is the
number of slots per site, and each site lies in at most `(4 q + 1) 55 ^ 3` of the cubes. Together
with the bounds of the norms and with the partial traces of the terms this proves
`ClockData.exists_coupling`, which is used in the proof of Theorem 4.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix Matrix.Norms.L2Operator
open WeldedHierarchy WeldedHierarchy.BDLDecoder
open CouplingPauli SharedBath.Lattice ClockCouplingSupport ClockCouplingStep

namespace ClockCoupling

/-! ## Cubes of side `37` -/

section Cube

variable {L : ℕ}

/-- The smallest corner of the cube of side `37` around the site `v`, cut off at the boundary. -/
def corner (v : Box3D L) : Box3D L :=
  fun μ => ⟨(v μ).val - 18, (Nat.sub_le _ _).trans_lt (v μ).isLt⟩

/-- The cube around `v` contains all sites within distance `18` of `v`. -/
theorem mem_cube {v w : Box3D L} (h : boxDist v w ≤ 18) : w ∈ boxCube (corner v) 37 := by
  rw [boxDist_le_iff] at h
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun μ => ?_⟩
  have h1 := h μ
  change (v μ).val - 18 ≤ (w μ).val ∧ (w μ).val < (v μ).val - 18 + 37
  omega

/-- If the cube around `v` contains `w`, then the coordinates of `v` lie in windows of length `55`
around those of `w`. -/
theorem window_of_mem_cube {v w : Box3D L} (h : w ∈ boxCube (corner v) 37) (μ : Fin 3) :
    ((w μ).val : ℤ) - 36 ≤ (v μ).val ∧ ((v μ).val : ℤ) < (w μ).val - 36 + (55 : ℕ) := by
  have h1 : (v μ).val - 18 ≤ (w μ).val ∧ (w μ).val < (v μ).val - 18 + 37 :=
    (Finset.mem_filter.1 h).2 μ
  omega

end Cube

/-! ## Matrices with one block -/

section Block

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A matrix that vanishes outside one block has at most the norm of this block. -/
theorem norm_le_of_block {f g : n → m} (hf : Function.Injective f) (hg : Function.Injective g)
    {M : Matrix m m ℂ} {S : Matrix n n ℂ} (h : ∀ i j, M (f i) (g j) = S i j)
    (h0 : ∀ p q, M p q ≠ 0 → p ∈ Set.range f ∧ q ∈ Set.range g) : ‖M‖ ≤ ‖S‖ := by
  have hM : M = (1 : Matrix m m ℂ).submatrix id f * S * (1 : Matrix m m ℂ).submatrix g id := by
    ext p q
    by_cases hp : p ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hp
      by_cases hq : q ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hq
        simp [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, hg.eq_iff, h]
      · have h1 : M (f i) q = 0 := by_contra fun h' => hq (h0 _ _ h').2
        have h2 : ∀ j, g j ≠ q := fun j hj => hq ⟨j, hj⟩
        simp [Matrix.mul_apply, Matrix.one_apply, h1, h2]
    · have h1 : M p q = 0 := by_contra fun h' => hp (h0 _ _ h').1
      have h2 : ∀ i, p ≠ f i := fun i hi => hp ⟨i, hi.symm⟩
      simp [Matrix.mul_apply, Matrix.one_apply, h1, h2]
  rw [hM]
  calc ‖(1 : Matrix m m ℂ).submatrix id f * S * (1 : Matrix m m ℂ).submatrix g id‖
      ≤ ‖(1 : Matrix m m ℂ).submatrix id f‖ * ‖S‖ * ‖(1 : Matrix m m ℂ).submatrix g id‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (by gcongr; exact Matrix.l2_opNorm_mul _ _)
    _ ≤ 1 * ‖S‖ * 1 := by
        gcongr
        · exact TraceNorm.norm_one_submatrix_le' hf
        · exact TraceNorm.norm_one_submatrix_le hg
    _ = ‖S‖ := by rw [one_mul, mul_one]

end Block

/-! ## Rules for the partial trace -/

section PartialTrace

variable {a c : Type} [Fintype a]

/-- The partial trace is compatible with scalar multiples. -/
theorem partialTraceLeft_smul (z : ℂ) (M : Matrix (a × c) (a × c) ℂ) :
    partialTraceLeft (z • M) = z • partialTraceLeft M := by
  ext x y
  simp [partialTraceLeft, Finset.mul_sum]

/-- The partial trace is additive. -/
theorem partialTraceLeft_add (M N : Matrix (a × c) (a × c) ℂ) :
    partialTraceLeft (M + N) = partialTraceLeft M + partialTraceLeft N := by
  ext x y
  simp [partialTraceLeft, Finset.sum_add_distrib]

/-- The partial trace is compatible with adjoints. -/
theorem partialTraceLeft_conjTranspose (M : Matrix (a × c) (a × c) ℂ) :
    partialTraceLeft Mᴴ = (partialTraceLeft M)ᴴ := by
  ext x y
  simp [partialTraceLeft]

/-- The partial trace of a Kronecker product is the second factor times the trace of the first. -/
theorem partialTraceLeft_kronecker (A : Matrix a a ℂ) (B : Matrix c c ℂ) :
    partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext x y
  simp [partialTraceLeft, Matrix.trace, Finset.sum_mul]

end PartialTrace

variable {k : ℕ} (Y : ClockData k)

/-! ## The steps -/

/-- The move of the clock does not change the support of a step on the spins. -/
theorem supportedOn_hop {x : Fin Y.len} {b : Bool × Bool} {A : Finset (Site k)}
    (h : SupportedOn A (Y.stepOp x b)) : SupportedOn A (Y.hop x b) := by
  obtain ⟨V₀, hV⟩ := h
  refine ⟨fun p q => if p.2.1 = b ∧ q.2.1 = b ∧ p.2.2.1 = x.succ ∧ q.2.2.1 = x.castSucc then
    V₀ (p.1, p.2.2.2) (q.1, q.2.2.2) else 0, fun s s' β β' => ?_⟩
  unfold ClockData.hop
  dsimp only
  rw [hV]
  split_ifs <;> rfl

/-- The partial trace of a step over the spins vanishes. -/
theorem partialTraceLeft_hop (x : Fin Y.len) (b : Bool × Bool) :
    partialTraceLeft (Y.hop x b) = 0 := by
  ext β β'
  change ∑ s, Y.hop x b (s, β) (s, β') = 0
  unfold ClockData.hop
  dsimp only
  by_cases h : β.1 = b ∧ β'.1 = b ∧ β.2.1 = x.succ ∧ β'.2.1 = x.castSucc
  · simp only [ite_eq_left h]
    exact congrFun (congrFun (partialTraceLeft_stepOp Y x b) β.2.2) β'.2.2
  · simp only [ite_eq_right h, Finset.sum_const_zero]

/-- The spins and the register at a fixed branch and a fixed clock position. -/
def place (b : Bool × Bool) (y : Fin (Y.len + 1)) (p : Spins k × ZMod (2 * Y.bound + 1)) :
    Spins k × Y.Bath := (p.1, b, y, p.2)

theorem place_injective (b : Bool × Bool) (y : Fin (Y.len + 1)) :
    Function.Injective (place Y b y) := by
  rintro ⟨s, E⟩ ⟨s', E'⟩ h
  simp only [place, Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 h.2

/-- A step, together with the move of the clock, is a contraction. -/
theorem norm_hop_le (x : Fin Y.len) (b : Bool × Bool) : ‖Y.hop x b‖ ≤ 1 := by
  refine le_trans ?_ (TraceNorm.norm_le_one_of_isometry (stepOp_isometry Y x b))
  refine norm_le_of_block (place_injective Y b x.succ) (place_injective Y b x.castSucc)
    (fun p q => ite_eq_left ⟨rfl, rfl, rfl, rfl⟩) fun p q hpq => ?_
  have h : p.2.1 = b ∧ q.2.1 = b ∧ p.2.2.1 = x.succ ∧ q.2.2.1 = x.castSucc :=
    by_contra fun h => hpq (ite_eq_right h)
  exact ⟨⟨(p.1, p.2.2.2), Prod.ext rfl (Prod.ext h.1.symm (Prod.ext h.2.2.1.symm rfl))⟩,
    ⟨(q.1, q.2.2.2), Prod.ext rfl (Prod.ext h.2.1.symm (Prod.ext h.2.2.2.symm rfl))⟩⟩

theorem amplitude_nonneg (x : Fin Y.len) : 0 ≤ Y.amplitude x := by
  unfold ClockData.amplitude
  positivity

/-- The hopping amplitudes are at most `1/κ`. -/
theorem amplitude_le (x : Fin Y.len) : Y.amplitude x ≤ 1 / Y.κ := by
  have hκ : (0 : ℝ) < Y.κ := Nat.cast_pos.2 Y.κ_pos
  have hx : (x.val : ℝ) + 1 ≤ Y.len := by exact_mod_cast x.isLt
  have hx0 : (0 : ℝ) ≤ x.val := Nat.cast_nonneg _
  have hlen : (0 : ℝ) < Y.len := by linarith
  have h : Real.sqrt ((x.val + 1) * (Y.len - x.val)) ≤ Y.len := by
    refine Real.sqrt_le_iff.2 ⟨hlen.le, ?_⟩
    rw [sq]
    exact mul_le_mul hx (by linarith) (by linarith) hlen.le
  unfold ClockData.amplitude
  rw [div_le_div_iff₀ (mul_pos hκ hlen) hκ, one_mul, mul_comm (Y.κ : ℝ)]
  exact mul_le_mul_of_nonneg_right h hκ.le

/-! ## The ramp terms -/

/-- The number of a ramp step among all steps. -/
def rampStep (p : Fin Y.ramp) : Fin Y.len :=
  ⟨Y.idle + p.val, by have := p.isLt; simp only [ClockData.len]; omega⟩

/-- The clock positions behind a ramp step. -/
def rampSwitch (p : Fin Y.ramp) : Matrix Y.Bath Y.Bath ℂ :=
  Matrix.diagonal fun y : Y.Bath => if Y.idle + p.val < y.2.1.val then 1 else 0

/-- A ramp term is the Pauli matrix `Z` on a pinned spin, switched on by the clock. -/
theorem rampTerm_eq (p : Fin Y.ramp) : Y.rampTerm p =
    (-(1 / Y.κ : ℝ) : ℂ) • (pauli (pinChain (Y.site (rampStep Y p)) rampSlot) ⊗ₖ rampSwitch Y p) :=
  rfl

/-- The Pauli matrix `Z` is self-adjoint. -/
theorem isHermitian_pauli_pinChain (v : Site k) (i : Fin qCodeBDL) :
    (pauli (pinChain v i)).IsHermitian := by
  have h : pauli (pinChain v i) = mat (weylPauliZ (singleSlotChain v i)) := by
    rw [pauli, pinChain, weylPauliX_zero]
    unfold mat
    rw [map_one, one_mul]
  rw [h]
  exact (map_star _ _).symm.trans (congrArg mat (weylPauliZ_isSelfAdjoint _).star_eq)

theorem isHermitian_rampSwitch (p : Fin Y.ramp) : (rampSwitch Y p).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun y => ?_)
  change star (if Y.idle + p.val < y.2.1.val then (1 : ℂ) else 0) = _
  split_ifs
  · exact star_one ℂ
  · exact star_zero ℂ

theorem norm_rampSwitch_le (p : Fin Y.ramp) : ‖rampSwitch Y p‖ ≤ 1 := by
  rw [rampSwitch, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => ?_
  split_ifs
  · exact norm_one.le
  · exact norm_zero.trans_le zero_le_one

/-- The Pauli matrix `Z` on a slot is not the identity. -/
theorem pinChain_ne_zero (v : Site k) (i : Fin qCodeBDL) : pinChain v i ≠ 0 := by
  intro h
  have h1 : singleSlotChain v i (v, i) = 0 := congrFun (congrArg Prod.fst h) (v, i)
  simp [singleSlotChain] at h1

/-- A ramp term acts on the spins at one site and on the clock. -/
theorem supportedOn_rampTerm (p : Fin Y.ramp) {A : Finset (Site k)}
    (hA : Y.site (rampStep Y p) ∈ A) : SupportedOn A (Y.rampTerm p) := by
  rw [rampTerm_eq]
  refine supportedOn_smul _ (supportedOn_of_commute fun h hh => ?_)
  have hsign : sign h (pinChain (Y.site (rampStep Y p)) rampSlot) = 1 := by
    refine sign_eq_one_of_disjoint fun q => ?_
    by_cases hq : q = (Y.site (rampStep Y p), rampSlot)
    · refine Or.inr (hh q ?_)
      rw [hq]
      exact hA
    · exact Or.inl (pinChain_apply_of_ne hq)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, pauli_mul_pauli,
    hsign, one_smul]

/-! ## The sites of the terms -/

/-- The site of a term, together with a number that distinguishes the terms with this site. -/
def labelSlot : Y.Label → Site k × ((Fin qCodeBDL × (Bool × Bool)) ⊕ Unit)
  | Sum.inl a => ((stepSlot Y a.1 a.2).1, Sum.inl ((stepSlot Y a.1 a.2).2, a.2))
  | Sum.inr p => (Y.site (rampStep Y p), Sum.inr ())

/-- Different qubits of the code have different slots. -/
theorem qubitSlot_injective (k : ℕ) : Function.Injective (qubitSlot k) :=
  (bdlQubitSiteSlot_injective k).comp (Equiv.injective _)

/-- The sites of the steps carry no qubit of the code. -/
theorem site_ne_qubitSlot (x : Fin Y.len) (j : Fin (qubitCount k)) :
    Y.site x ≠ (qubitSlot k j).1 := by
  rw [qubitSlot, bdlQubitSiteSlot_eq]
  exact Y.site_free x _

/-- Different steps of a branch act on different slots. -/
theorem stepSlot_injective (b : Bool × Bool) : Function.Injective fun x => stepSlot Y x b := by
  intro x x' h
  dsimp only at h
  rcases stepChain_cases Y x b with ⟨-, h1⟩ | ⟨hx, -, -, h1⟩ <;>
    rcases stepChain_cases Y x' b with ⟨-, h2⟩ | ⟨hx', -, -, h2⟩ <;> rw [h1, h2] at h
  · exact Y.site_injective (Prod.ext_iff.1 h).1
  · exact absurd (Prod.ext_iff.1 h).1 (site_ne_qubitSlot Y _ _)
  · exact absurd (Prod.ext_iff.1 h).1.symm (site_ne_qubitSlot Y _ _)
  · have h3 : x.val - (Y.idle + Y.ramp) = x'.val - (Y.idle + Y.ramp) :=
      congrArg Fin.val (qubitSlot_injective k h)
    exact Fin.ext (by omega)

/-- A term is determined by its site and its number there. -/
theorem labelSlot_injective : Function.Injective (labelSlot Y) := by
  rintro (⟨x, b⟩ | p) (⟨x', b'⟩ | p') h
  · have h1 := Prod.ext_iff.1 h
    have h2 := Prod.ext_iff.1 (Sum.inl.inj h1.2)
    obtain rfl : b = b' := h2.2
    obtain rfl : x = x' := stepSlot_injective Y b (Prod.ext h1.1 h2.1)
    rfl
  · exact absurd (Prod.ext_iff.1 h).2 Sum.inl_ne_inr
  · exact absurd (Prod.ext_iff.1 h).2 Sum.inr_ne_inl
  · have h1 : Y.idle + p.val = Y.idle + p'.val :=
      congrArg Fin.val (Y.site_injective (Prod.ext_iff.1 h).1)
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- If `f` is injective, then a set has at most `N` times as many elements as `f` has first
components on it, where `N` is the size of the type of the second components. -/
theorem card_le_of_injective {α β γ : Type} [Fintype γ] [DecidableEq β] {f : α → β × γ}
    (hf : Function.Injective f) (S : Finset α) :
    S.card ≤ Fintype.card γ * (S.image fun a => (f a).1).card := by
  refine Finset.card_le_mul_card_image (f := fun a => (f a).1) S _ fun v _ => ?_
  refine Finset.card_le_card_of_injOn (t := Finset.univ) (fun a => (f a).2)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun a ha a' ha' h => ?_
  exact hf (Prod.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 ha').2.symm) h)

/-- Each site lies in a bounded number of the cubes of the terms. -/
theorem card_filter_mem_cube_le (w : Site k) :
    (Finset.univ.filter fun a : Y.Label => w ∈ boxCube (corner (labelSlot Y a).1) 37).card ≤
      (qCodeBDL * 4 + 1) * 55 ^ 3 := by
  classical
  have hcard : Fintype.card ((Fin qCodeBDL × (Bool × Bool)) ⊕ Unit) = qCodeBDL * 4 + 1 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_unit]
  rw [← hcard]
  refine (card_le_of_injective (labelSlot_injective Y) _).trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_of_window _ (fun μ => ((w μ).val : ℤ) - 36) fun v hv μ => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  exact window_of_mem_cube (Finset.mem_filter.1 ha).2 μ

/-! ## The terms -/

/-- The Hamiltonian of the bath is self-adjoint. -/
theorem isHermitian_HB : Y.HB.IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _)

/-- The terms are self-adjoint. -/
theorem isHermitian_V (a : Y.Label) : (Y.V a).IsHermitian := by
  rcases a with a | p
  · change ((Y.amplitude a.1 : ℂ) • (Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ))ᴴ =
      (Y.amplitude a.1 : ℂ) • (Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, add_comm]
  · change (Y.rampTerm p)ᴴ = Y.rampTerm p
    rw [rampTerm_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      (isHermitian_pauli_pinChain _ _).eq, (isHermitian_rampSwitch Y p).eq, star_neg,
      Complex.star_def, Complex.conj_ofReal]

/-- Each term is supported in the cube around its site, and on the bath. -/
theorem supportedOn_V (a : Y.Label) :
    SupportedOn (boxCube (corner (labelSlot Y a).1) 37) (Y.V a) := by
  rcases a with a | p
  · have h : SupportedOn (boxCube (corner (stepSlot Y a.1 a.2).1) 37) (Y.hop a.1 a.2) :=
      supportedOn_hop Y (supportedOn_stepOp Y a.1 a.2 fun w hw => mem_cube hw)
    exact supportedOn_smul _ (supportedOn_add h (supportedOn_conjTranspose h))
  · exact supportedOn_rampTerm Y p (mem_cube ((boxDist_self _).trans_le (Nat.zero_le _)))

/-- The terms have norm at most `2/κ`. -/
theorem norm_V_le (a : Y.Label) : ‖Y.V a‖ ≤ 2 / Y.κ := by
  have hκ : (0 : ℝ) < Y.κ := Nat.cast_pos.2 Y.κ_pos
  rcases a with a | p
  · change ‖(Y.amplitude a.1 : ℂ) • (Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ)‖ ≤ 2 / Y.κ
    have h1 : ‖Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      linarith [norm_hop_le Y a.1 a.2]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (amplitude_nonneg Y a.1)]
    calc Y.amplitude a.1 * ‖Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ‖ ≤ 1 / Y.κ * 2 :=
          mul_le_mul (amplitude_le Y a.1) h1 (norm_nonneg _) (by positivity)
      _ = 2 / Y.κ := by ring
  · change ‖Y.rampTerm p‖ ≤ 2 / Y.κ
    have h1 : ‖pauli (pinChain (Y.site (rampStep Y p)) rampSlot) ⊗ₖ rampSwitch Y p‖ ≤ 1 := by
      have h2 : pauli (pinChain (Y.site (rampStep Y p)) rampSlot) ⊗ₖ rampSwitch Y p =
          (pauli (pinChain (Y.site (rampStep Y p)) rampSlot) ⊗ₖ (1 : Matrix Y.Bath Y.Bath ℂ)) *
            ((1 : Matrix (Spins k) (Spins k) ℂ) ⊗ₖ rampSwitch Y p) := by
        rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
      rw [h2]
      refine (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      · exact (TraceNorm.norm_kronecker_one_le _).trans
          (TraceNorm.norm_le_one_of_isometry (pauli_conjTranspose_mul_self _))
      · exact (TraceNorm.norm_one_kronecker_le _).trans (norm_rampSwitch_le Y p)
    rw [rampTerm_eq, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Y.κ)]
    calc 1 / (Y.κ : ℝ) * ‖pauli (pinChain (Y.site (rampStep Y p)) rampSlot) ⊗ₖ rampSwitch Y p‖
        ≤ 1 / Y.κ * 1 := by gcongr
      _ ≤ 2 / Y.κ := by
          rw [mul_one]
          gcongr
          norm_num

/-- The partial traces of the terms over the spins vanish. -/
theorem partialTraceLeft_V (a : Y.Label) : partialTraceLeft (Y.V a) = 0 := by
  rcases a with a | p
  · change partialTraceLeft ((Y.amplitude a.1 : ℂ) • (Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ)) = 0
    rw [partialTraceLeft_smul, partialTraceLeft_add, partialTraceLeft_conjTranspose,
      partialTraceLeft_hop, Matrix.conjTranspose_zero, add_zero, smul_zero]
  · change partialTraceLeft (Y.rampTerm p) = 0
    rw [rampTerm_eq, partialTraceLeft_smul, partialTraceLeft_kronecker,
      trace_pauli (pinChain_ne_zero _ _), zero_smul, smul_zero]

end ClockCoupling

open ClockCoupling

/-- The terms of the clock model form a coupling with a range and an incidence that do not depend on
the size of the lattice. The terms have norm at most `2/κ`, and their partial traces over the spins
vanish. -/
theorem ClockData.exists_coupling : ∃ R d₀ : ℕ, ∀ (k : ℕ) (Y : ClockData k),
    ∃ c : Coupling k Y.Bath Y.Label R d₀, c.HB = Y.HB ∧ c.V = Y.V ∧
      (∀ a, ‖c.V a‖ ≤ 2 / Y.κ) ∧ ∀ a, partialTraceLeft (c.V a) = 0 :=
  ⟨37, (qCodeBDL * 4 + 1) * 55 ^ 3, fun _ Y =>
    ⟨{  HB := Y.HB
        HB_hermitian := isHermitian_HB Y
        V := Y.V
        V_hermitian := isHermitian_V Y
        corner := fun a => corner (labelSlot Y a).1
        side := fun _ => 37
        one_le_side := fun _ => Nat.succ_pos 36
        side_le := fun _ => le_rfl
        supported := supportedOn_V Y
        multiplicity := card_filter_mem_cube_le Y },
      rfl, rfl, norm_V_le Y, partialTraceLeft_V Y⟩⟩

end SharedBath
