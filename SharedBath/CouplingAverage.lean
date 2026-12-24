import SharedBath.CouplingPauli

/-!
# Pauli components of an operator that acts on a region and on the bath

Let `V` be a matrix on the spins and the bath that acts on the spins in a region `A` and on the
bath. For a Pauli operator `P` with chains supported on `A`, its component is the average

`V_P = |𝒫|⁻¹ ∑ R, ω(P, R) R V R⁻¹`

over the finite group `𝒫` of chains supported on `A`, where `ω(P, R) = ±1` is the commutation sign.
The components add up to `V` (`sum_component`). Every Pauli operator `g` on the whole lattice
commutes with `V_P` up to the sign `ω(P, g)` (`component_mul_U`). A component is self-adjoint if `V`
is, and its norm is at most the norm of `V` (`component_isHermitian`, `norm_component_le`).
-/

noncomputable section

namespace SharedBath.CouplingAverage

open CouplingPauli

variable {L q : ℕ} {b : Type} [Fintype b] [DecidableEq b]

/-! ## Conjugation with Pauli operators -/

/-- The conjugation `V ↦ U_g V U_g⁻¹` with a Pauli operator. -/
def conj (g : Chains L q) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) :
    Matrix (Conf L q × b) (Conf L q × b) ℂ := U b g * V * star (U b g)

theorem conj_zero (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) : conj 0 V = V := by
  rw [conj, U_zero, star_one, one_mul, mul_one]

/-- The signs of products of Pauli operators cancel in conjugations. -/
theorem conj_add (g h : Chains L q) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) :
    conj (g + h) V = conj g (conj h V) := by
  unfold conj
  rw [U_add, star_smul, star_pauliPhase, star_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, pauliPhase_mul_self, one_smul]
  simp only [mul_assoc]

theorem conj_smul (g : Chains L q) (z : ℂ) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) :
    conj g (z • V) = z • conj g V := by
  unfold conj
  rw [mul_smul_comm, smul_mul_assoc]

theorem conj_sum {ι : Type*} (s : Finset ι) (g : Chains L q)
    (V : ι → Matrix (Conf L q × b) (Conf L q × b) ℂ) :
    conj g (∑ i ∈ s, V i) = ∑ i ∈ s, conj g (V i) := by
  unfold conj
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Conjugation with a Pauli operator preserves self-adjointness. -/
theorem conj_isHermitian (g : Chains L q) {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : V.IsHermitian) : (conj g V).IsHermitian := by
  unfold conj
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ hV

/-- Conjugation with a Pauli operator whose chains vanish on `A` fixes the operators that act on the
spins in `A` and on the bath. -/
theorem conj_eq_self {A : Finset (Box3D L)} {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : ActsOn A V) {g : Chains L q} (h₁ : ∀ p, p.1 ∈ A → g.1 p = 0)
    (h₂ : ∀ p, p.1 ∈ A → g.2 p = 0) : conj g V = V := by
  rw [conj, hV.U_mul h₁ h₂, mul_assoc, Unitary.mul_star_self_of_mem (U_mem_unitary g), mul_one]

open scoped Matrix.Norms.L2Operator in
/-- The operator norm is invariant under conjugation with a unitary matrix. -/
theorem norm_unitary_mul_mul_star {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : W ∈ unitary (Matrix n n ℂ)) (V : Matrix n n ℂ) : ‖W * V * star W‖ = ‖V‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hW), CStarRing.norm_mem_unitary_mul _ hW]

open scoped Matrix.Norms.L2Operator in
/-- Conjugation with a Pauli operator preserves the norm. -/
theorem norm_conj (g : Chains L q) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) :
    ‖conj g V‖ = ‖V‖ := norm_unitary_mul_mul_star (U_mem_unitary g) V

/-! ## Chains supported on a region -/

/-- The slots at the sites of `A`. -/
abbrev Slot (A : Finset (Box3D L)) (q : ℕ) : Type := {p : BoxSlot3D L q // p.1 ∈ A}

/-- The pairs of chains on the slots at the sites of `A`. -/
abbrev LocalChains (A : Finset (Box3D L)) (q : ℕ) : Type :=
  (Slot A q → ZMod 2) × (Slot A q → ZMod 2)

/-- The extension by zero of a chain on the slots at the sites of `A`. -/
def extendChain (A : Finset (Box3D L)) (a : Slot A q → ZMod 2) : BoxSlot3D L q → ZMod 2 :=
  fun p => if h : p.1 ∈ A then a ⟨p, h⟩ else 0

/-- The extension by zero of a pair of chains on the slots at the sites of `A`. -/
def extend (A : Finset (Box3D L)) (P : LocalChains A q) : Chains L q :=
  (extendChain A P.1, extendChain A P.2)

/-- The restriction of a pair of chains to the slots at the sites of `A`. -/
def restrict (A : Finset (Box3D L)) (g : Chains L q) : LocalChains A q :=
  (fun p => g.1 p.1, fun p => g.2 p.1)

theorem extendChain_of_mem (A : Finset (Box3D L)) (a : Slot A q → ZMod 2) {p : BoxSlot3D L q}
    (h : p.1 ∈ A) : extendChain A a p = a ⟨p, h⟩ := dite_eq_left h

theorem extendChain_of_notMem (A : Finset (Box3D L)) (a : Slot A q → ZMod 2) {p : BoxSlot3D L q}
    (h : p.1 ∉ A) : extendChain A a p = 0 := dite_eq_right h

theorem extendChain_add (A : Finset (Box3D L)) (a a' : Slot A q → ZMod 2) :
    extendChain A (a + a') = extendChain A a + extendChain A a' := by
  funext p
  by_cases h : p.1 ∈ A
  · simp only [Pi.add_apply, extendChain_of_mem A _ h]
  · simp only [Pi.add_apply, extendChain_of_notMem A _ h, add_zero]

theorem extend_add (A : Finset (Box3D L)) (P P' : LocalChains A q) :
    extend A (P + P') = extend A P + extend A P' :=
  Prod.ext (extendChain_add A _ _) (extendChain_add A _ _)

theorem extend_zero (A : Finset (Box3D L)) : extend A (0 : LocalChains A q) = 0 := by
  have h : extendChain A (0 : Slot A q → ZMod 2) = 0 := by
    funext p
    by_cases h : p.1 ∈ A
    · rw [extendChain_of_mem A _ h]; rfl
    · rw [extendChain_of_notMem A _ h]; rfl
  exact Prod.ext h h

/-- The pairing of a chain supported on `A` with an arbitrary chain only depends on the restriction
of the latter to `A`. -/
theorem pauliPhase_extendChain (A : Finset (Box3D L)) (a : Slot A q → ZMod 2)
    (c : BoxSlot3D L q → ZMod 2) :
    pauliPhase (extendChain A a) c =
      pauliPhase (extendChain A a) (extendChain A fun p => c p.1) := by
  have h : ∑ p, extendChain A a p * c p =
      ∑ p, extendChain A a p * extendChain A (fun p : Slot A q => c p.1) p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ A
    · rw [extendChain_of_mem A _ hp, extendChain_of_mem A _ hp]
    · rw [extendChain_of_notMem A _ hp, zero_mul, zero_mul]
  unfold pauliPhase
  rw [h]

theorem pauliPhase_comm {Q : Type*} [Fintype Q] (a c : Q → ZMod 2) :
    pauliPhase a c = pauliPhase c a := by
  unfold pauliPhase
  simp only [mul_comm]

/-- The commutation sign of a Pauli operator supported on `A` with an arbitrary Pauli operator only
depends on the restriction of the latter to `A`. -/
theorem sign_extend (A : Finset (Box3D L)) (P : LocalChains A q) (g : Chains L q) :
    sign (extend A P) g = sign (extend A P) (extend A (restrict A g)) := by
  unfold sign
  rw [pauliPhase_comm g.1, pauliPhase_comm (extend A (restrict A g)).1]
  exact congrArg₂ (· * ·) (pauliPhase_extendChain A P.1 g.2) (pauliPhase_extendChain A P.2 g.1)

theorem pauliPhase_zero_left {Q : Type*} [Fintype Q] (c : Q → ZMod 2) : pauliPhase 0 c = 1 := by
  simp [pauliPhase]

theorem sign_zero_right (g : Chains L q) : sign g 0 = 1 := by
  unfold sign
  rw [Prod.fst_zero, Prod.snd_zero, pauliPhase_comm, pauliPhase_zero_left, pauliPhase_zero_left,
    one_mul]

/-- The pairing of a chain with the indicator chain of a slot where it does not vanish is `-1`. -/
theorem pauliPhase_extendChain_single (A : Finset (Box3D L)) (a : Slot A q → ZMod 2)
    {p : Slot A q} (hp : a p ≠ 0) :
    pauliPhase (extendChain A (Pi.single p 1)) (extendChain A a) = -1 := by
  have h : ∑ p', extendChain A (Pi.single p 1) p' * extendChain A a p' = a p := by
    rw [Finset.sum_eq_single p.1]
    · rw [extendChain_of_mem A _ p.2, extendChain_of_mem A _ p.2, Pi.single_eq_same, one_mul]
    · intro p' _ hp'
      by_cases hA : p'.1 ∈ A
      · rw [extendChain_of_mem A _ hA, Pi.single_eq_of_ne, zero_mul]
        exact fun h => hp' (congrArg Subtype.val h)
      · rw [extendChain_of_notMem A _ hA, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  unfold pauliPhase
  rw [h, ite_eq_right hp]

/-- A nonzero pair of chains on `A` anticommutes with some Pauli operator supported on `A`. -/
theorem exists_sign_extend_eq_neg_one (A : Finset (Box3D L)) {r : LocalChains A q} (hr : r ≠ 0) :
    ∃ P : LocalChains A q, sign (extend A P) (extend A r) = -1 := by
  have h : (∃ p, r.1 p ≠ 0) ∨ ∃ p, r.2 p ≠ 0 := by
    by_contra! h
    exact hr (Prod.ext (funext h.1) (funext h.2))
  have h₀ : extendChain A (0 : Slot A q → ZMod 2) = 0 :=
    congrArg Prod.fst (extend_zero A)
  rcases h with ⟨p, hp⟩ | ⟨p, hp⟩
  · refine ⟨(0, Pi.single p 1), ?_⟩
    change pauliPhase (extendChain A 0) _ * pauliPhase (extendChain A r.1) (extendChain A _) = -1
    rw [h₀, pauliPhase_zero_left, one_mul, pauliPhase_comm, pauliPhase_extendChain_single A _ hp]
  · refine ⟨(Pi.single p 1, 0), ?_⟩
    change pauliPhase (extendChain A _) (extendChain A r.2) * pauliPhase _ (extendChain A 0) = -1
    rw [h₀, pauliPhase_comm _ 0, pauliPhase_zero_left, mul_one,
      pauliPhase_extendChain_single A _ hp]

/-- Orthogonality of characters: the signs of a nonzero pair of chains on `A` with all Pauli
operators supported on `A` add up to zero. -/
theorem sum_sign_extend (A : Finset (Box3D L)) (r : LocalChains A q) :
    ∑ P : LocalChains A q, sign (extend A P) (extend A r) =
      if r = 0 then (Fintype.card (LocalChains A q) : ℂ) else 0 := by
  split_ifs with hr
  · subst hr
    simp only [extend_zero, sign_zero_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  · obtain ⟨P₀, hP₀⟩ := exists_sign_extend_eq_neg_one A hr
    have h : ∑ P : LocalChains A q, sign (extend A P) (extend A r) =
        -∑ P : LocalChains A q, sign (extend A P) (extend A r) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight P₀)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Equiv.coe_addRight, extend_add, sign_add_left, hP₀, mul_neg_one]
    exact self_eq_neg.1 h

/-! ## Pauli components -/

/-- The component of `V` for the Pauli operator with chains `P` on `A`. -/
def component (A : Finset (Box3D L)) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ)
    (P : LocalChains A q) : Matrix (Conf L q × b) (Conf L q × b) ℂ :=
  (Fintype.card (LocalChains A q) : ℂ)⁻¹ •
    ∑ r : LocalChains A q, sign (extend A P) (extend A r) • conj (extend A r) V

/-- The sum of all Pauli components of `V` is `V`. -/
theorem sum_component (A : Finset (Box3D L)) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) :
    ∑ P : LocalChains A q, component A V P = V := by
  unfold component
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_sign_extend, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [extend_zero, conj_zero, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- A pair of chains is the sum of its restriction to `A` and of a pair that vanishes on `A`. -/
theorem exists_eq_extend_add (A : Finset (Box3D L)) (g : Chains L q) :
    ∃ g' : Chains L q, (∀ p, p.1 ∈ A → g'.1 p = 0) ∧ (∀ p, p.1 ∈ A → g'.2 p = 0) ∧
      g = extend A (restrict A g) + g' := by
  refine ⟨g - extend A (restrict A g), fun p hp => ?_, fun p hp => ?_, by abel⟩
  · change g.1 p - extendChain A (restrict A g).1 p = 0
    rw [extendChain_of_mem A _ hp]
    exact sub_self _
  · change g.2 p - extendChain A (restrict A g).2 p = 0
    rw [extendChain_of_mem A _ hp]
    exact sub_self _

/-- Conjugation of a Pauli component with a Pauli operator gives a sign. -/
theorem conj_component {A : Finset (Box3D L)} {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : ActsOn A V) (P : LocalChains A q) (g : Chains L q) :
    conj g (component A V P) = sign (extend A P) g • component A V P := by
  obtain ⟨g', h₁, h₂, hg⟩ := exists_eq_extend_add A g
  have h : ∀ r : LocalChains A q,
      conj g (conj (extend A r) V) = conj (extend A (restrict A g + r)) V := by
    intro r
    have hr : g + extend A r = extend A (restrict A g + r) + g' := by
      rw [extend_add]
      nth_rewrite 1 [hg]
      abel
    rw [← conj_add, hr, conj_add, conj_eq_self hV h₁ h₂]
  unfold component
  rw [conj_smul, conj_sum, smul_comm (sign (extend A P) g)]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft (restrict A g))
    (fun r => sign (extend A P) (extend A r) • conj (extend A r) V), Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conj_smul, h, Equiv.coe_addLeft, smul_smul, sign_extend A P g, extend_add A (restrict A g) r,
    sign_add_right, ← mul_assoc, sign_mul_self, one_mul]

/-- A Pauli component commutes with every Pauli operator up to the commutation sign. -/
theorem component_mul_U {A : Finset (Box3D L)} {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : ActsOn A V) (P : LocalChains A q) (g : Chains L q) :
    component A V P * U b g = sign (extend A P) g • (U b g * component A V P) := by
  have h := congrArg (fun M => sign (extend A P) g • (M * U b g)) (conj_component hV P g)
  simp only [conj, mul_assoc, Unitary.star_mul_self_of_mem (U_mem_unitary g), mul_one,
    smul_mul_assoc, smul_smul, sign_mul_self, one_smul] at h
  exact h.symm

/-- An average of self-adjoint matrices with real weights is self-adjoint. -/
theorem isHermitian_average {n ι : Type*} [Fintype ι] {z : ι → ℂ} (hz : ∀ i, star (z i) = z i)
    (N : ℕ) {W : ι → Matrix n n ℂ} (hW : ∀ i, (W i).IsHermitian) :
    ((N : ℂ)⁻¹ • ∑ i, z i • W i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_inv₀, star_natCast]
  simp only [Matrix.conjTranspose_smul, hz, (hW _).eq]

/-- The norm of a signed average is at most a common bound of the norms. -/
theorem norm_average_le {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    [Nonempty ι] {z : ι → ℂ} (hz : ∀ i, z i = 1 ∨ z i = -1) {W : ι → E} {J : ℝ}
    (hW : ∀ i, ‖W i‖ ≤ J) : ‖(Fintype.card ι : ℂ)⁻¹ • ∑ i, z i • W i‖ ≤ J := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hterm : ∀ i, ‖z i • W i‖ ≤ J := by
    intro i
    rcases hz i with h | h
    · rw [h, one_smul]
      exact hW i
    · rw [h, neg_one_smul, norm_neg]
      exact hW i
  calc ‖(Fintype.card ι : ℂ)⁻¹ • ∑ i, z i • W i‖
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖z i • W i‖ := by
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, J :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i)
          (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard,
          one_mul]

/-- The Pauli components of a self-adjoint matrix are self-adjoint. -/
theorem component_isHermitian (A : Finset (Box3D L))
    {V : Matrix (Conf L q × b) (Conf L q × b) ℂ} (hV : V.IsHermitian) (P : LocalChains A q) :
    (component A V P).IsHermitian :=
  isHermitian_average (fun _ => star_sign _ _) _ fun _ => conj_isHermitian _ hV

open scoped Matrix.Norms.L2Operator in
/-- The norm of a Pauli component of `V` is at most the norm of `V`. -/
theorem norm_component_le (A : Finset (Box3D L)) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ)
    (P : LocalChains A q) : ‖component A V P‖ ≤ ‖V‖ :=
  norm_average_le (fun _ => sign_eq_one_or _ _) fun _ => (norm_conj _ V).le

end SharedBath.CouplingAverage
