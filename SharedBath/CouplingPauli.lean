import SharedBath.Memory
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Pauli operators on the spins and the bath

Operators on the spins are extended to matrices on the spins and the bath by the homomorphism
`ampl : T ↦ T ⊗ 1` of star algebras. This file computes the entries of the matrices `X(c) ⊗ 1` and
`Z(a) ⊗ 1`, and it defines the Pauli operators `U b g`, which are unitary and commute up to the sign
`sign g h` (`U_mul_U`). A matrix that acts on the spins in a region and on the bath (`ActsOn`)
commutes with all Pauli operators whose chains vanish on this region (`ActsOn.U_mul`).

The side `L` of the lattice and the number `q` of slots per site are arbitrary.
-/

noncomputable section

namespace SharedBath.CouplingPauli

open scoped Kronecker Matrix

variable {L q : ℕ} {b : Type} [Fintype b] [DecidableEq b]

/-- The spin configurations of the lattice of side `L` with `q` slots per site. -/
abbrev Conf (L q : ℕ) : Type := Box3D L → CodeSlotConfig q

/-- The operators on the spin Hilbert space. -/
abbrev Op (L q : ℕ) : Type :=
  ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
    ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))

/-- The pairs of chains `(a, b)` of a Pauli operator. -/
abbrev Chains (L q : ℕ) : Type := (BoxSlot3D L q → ZMod 2) × (BoxSlot3D L q → ZMod 2)

/-- The map `T ↦ T ⊗ 1` from operators on the spins to matrices on the spins and the bath. -/
def ampl (L q : ℕ) (b : Type) [Fintype b] [DecidableEq b] :
    Op L q →⋆ₐ[ℂ] Matrix (Conf L q × b) (Conf L q × b) ℂ where
  toFun T := (Matrix.toEuclideanCLM (n := Conf L q) (𝕜 := ℂ)).symm T ⊗ₖ (1 : Matrix b b ℂ)
  map_one' := by rw [map_one, Matrix.one_kronecker_one]
  map_mul' S T := by rw [map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := by rw [map_zero, Matrix.zero_kronecker]
  map_add' S T := by rw [map_add, Matrix.add_kronecker]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
  map_star' T := by
    simp only [map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

theorem ampl_apply (T : Op L q) :
    ampl L q b T =
      (Matrix.toEuclideanCLM (n := Conf L q) (𝕜 := ℂ)).symm T ⊗ₖ (1 : Matrix b b ℂ) := rfl

/-- The entries of the matrix of an operator in the computational basis. -/
theorem symm_toEuclideanCLM_apply (T : Op L q) (s s' : Conf L q) :
    (Matrix.toEuclideanCLM (n := Conf L q) (𝕜 := ℂ)).symm T s s' =
      (T (WithLp.toLp 2 (Pi.single s' 1))).ofLp s := by
  obtain ⟨M, rfl⟩ : ∃ M, Matrix.toEuclideanCLM (n := Conf L q) (𝕜 := ℂ) M = T :=
    ⟨_, StarAlgEquiv.apply_symm_apply _ T⟩
  rw [StarAlgEquiv.symm_apply_apply, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  rfl

/-- The entries of `X(c) ⊗ 1`. -/
theorem ampl_weylPauliX_apply (c : BoxSlot3D L q → ZMod 2) (x y : Conf L q × b) :
    ampl L q b (weylPauliX c) x y = if (flipCodeConfig c x.1, x.2) = y then 1 else 0 := by
  obtain ⟨s, β⟩ := x
  obtain ⟨s', β'⟩ := y
  rw [ampl_apply, Matrix.kronecker_apply, symm_toEuclideanCLM_apply, Matrix.one_apply]
  change (Pi.single s' (1 : ℂ) : Conf L q → ℂ) (flipCodeConfig c s) * _ = _
  rw [Pi.single_apply]
  simp only [Prod.mk.injEq]
  by_cases h₁ : flipCodeConfig c s = s' <;> by_cases h₂ : β = β' <;> simp [h₁, h₂]

/-- The entries of `Z(a) ⊗ 1`. -/
theorem ampl_weylPauliZ_apply (a : BoxSlot3D L q → ZMod 2) (x y : Conf L q × b) :
    ampl L q b (weylPauliZ a) x y =
      if x = y then pauliPhase a (codeConfigBits x.1) else 0 := by
  obtain ⟨s, β⟩ := x
  obtain ⟨s', β'⟩ := y
  rw [ampl_apply, Matrix.kronecker_apply, symm_toEuclideanCLM_apply, Matrix.one_apply]
  change (pauliPhase a (codeConfigBits s) * (Pi.single s' (1 : ℂ) : Conf L q → ℂ) s) * _ = _
  rw [Pi.single_apply]
  simp only [Prod.mk.injEq]
  by_cases h₁ : s = s' <;> by_cases h₂ : β = β' <;> simp [h₁, h₂]

/-- Multiplication with `X(c) ⊗ 1` from the left permutes the rows. -/
theorem ampl_weylPauliX_mul_apply (c : BoxSlot3D L q → ZMod 2)
    (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) (x y : Conf L q × b) :
    (ampl L q b (weylPauliX c) * V) x y = V (flipCodeConfig c x.1, x.2) y := by
  simp only [Matrix.mul_apply, ampl_weylPauliX_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Multiplication with `X(c) ⊗ 1` from the right permutes the columns. -/
theorem mul_ampl_weylPauliX_apply (c : BoxSlot3D L q → ZMod 2)
    (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) (x y : Conf L q × b) :
    (V * ampl L q b (weylPauliX c)) x y = V x (flipCodeConfig c y.1, y.2) := by
  have h : ∀ z : Conf L q × b, (flipCodeConfig c z.1, z.2) = y ↔
      z = (flipCodeConfig c y.1, y.2) := by
    intro z
    constructor
    · rintro rfl
      simp only [flipCodeConfig_involutive c z.1]
    · rintro rfl
      simp only [flipCodeConfig_involutive c y.1]
  simp only [Matrix.mul_apply, ampl_weylPauliX_apply, h, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Multiplication with `Z(a) ⊗ 1` from the left multiplies the rows by signs. -/
theorem ampl_weylPauliZ_mul_apply (a : BoxSlot3D L q → ZMod 2)
    (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) (x y : Conf L q × b) :
    (ampl L q b (weylPauliZ a) * V) x y = pauliPhase a (codeConfigBits x.1) * V x y := by
  simp only [Matrix.mul_apply, ampl_weylPauliZ_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Multiplication with `Z(a) ⊗ 1` from the right multiplies the columns by signs. -/
theorem mul_ampl_weylPauliZ_apply (a : BoxSlot3D L q → ZMod 2)
    (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) (x y : Conf L q × b) :
    (V * ampl L q b (weylPauliZ a)) x y = V x y * pauliPhase a (codeConfigBits y.1) := by
  have h : ∀ z : Conf L q × b, (if z = y then pauliPhase a (codeConfigBits z.1) else 0) =
      if z = y then pauliPhase a (codeConfigBits y.1) else 0 := by
    intro z
    split_ifs with hz
    · rw [hz]
    · rfl
  simp only [Matrix.mul_apply, ampl_weylPauliZ_apply, h, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## Operators that act on the spins in a region and on the bath -/

/-- `V` acts on the spins at the sites in `A` and on the bath. This is `SupportedOn` in terms of
the entries of `V`, for a lattice of arbitrary side. -/
structure ActsOn (A : Finset (Box3D L)) (V : Matrix (Conf L q × b) (Conf L q × b) ℂ) : Prop where
  eq_zero : ∀ x y : Conf L q × b, ¬ (∀ v, v ∉ A → x.1 v = y.1 v) → V x y = 0
  congr : ∀ x y x' y' : Conf L q × b, (∀ v, v ∉ A → x.1 v = y.1 v) →
    (∀ v, v ∉ A → x'.1 v = y'.1 v) → (∀ v ∈ A, x.1 v = x'.1 v) → (∀ v ∈ A, y.1 v = y'.1 v) →
    x.2 = x'.2 → y.2 = y'.2 → V x y = V x' y'

theorem flipCodeConfig_apply_eq_iff (c : BoxSlot3D L q → ZMod 2) (s t : Conf L q) (v : Box3D L) :
    flipCodeConfig c s v = t v ↔ s v = flipCodeConfig c t v := by
  constructor
  · intro h
    have := congrFun (flipCodeConfig_involutive c s) v
    rw [← this]
    funext i
    change xor (flipCodeConfig c s v i) _ = xor (t v i) _
    rw [h]
  · intro h
    have := congrFun (flipCodeConfig_involutive c t) v
    rw [← this]
    funext i
    change xor (s v i) _ = xor (flipCodeConfig c t v i) _
    rw [h]

theorem flipCodeConfig_apply_of_eq_zero {A : Finset (Box3D L)} {c : BoxSlot3D L q → ZMod 2}
    (hc : ∀ p, p.1 ∈ A → c p = 0) (s : Conf L q) {v : Box3D L} (hv : v ∈ A) :
    flipCodeConfig c s v = s v := by
  funext i
  change xor (s v i) (zmod2ToBool (c (v, i))) = s v i
  rw [hc (v, i) hv]
  simp [zmod2ToBool]

/-- `X(c)` commutes with an operator that acts on a region where `c` vanishes. -/
theorem ActsOn.weylPauliX_mul {A : Finset (Box3D L)} {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : ActsOn A V) {c : BoxSlot3D L q → ZMod 2} (hc : ∀ p, p.1 ∈ A → c p = 0) :
    ampl L q b (weylPauliX c) * V = V * ampl L q b (weylPauliX c) := by
  ext x y
  rw [ampl_weylPauliX_mul_apply, mul_ampl_weylPauliX_apply]
  by_cases h : ∀ v, v ∉ A → flipCodeConfig c x.1 v = y.1 v
  · refine hV.congr _ _ _ _ h (fun v hv => (flipCodeConfig_apply_eq_iff c _ _ v).1 (h v hv))
      (fun v hv => flipCodeConfig_apply_of_eq_zero hc _ hv)
      (fun v hv => (flipCodeConfig_apply_of_eq_zero hc _ hv).symm) rfl rfl
  · rw [hV.eq_zero _ _ h, hV.eq_zero]
    intro h'
    exact h fun v hv => (flipCodeConfig_apply_eq_iff c _ _ v).2 (h' v hv)

/-- `Z(a)` commutes with an operator that acts on a region where `a` vanishes. -/
theorem ActsOn.weylPauliZ_mul {A : Finset (Box3D L)} {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : ActsOn A V) {a : BoxSlot3D L q → ZMod 2} (ha : ∀ p, p.1 ∈ A → a p = 0) :
    ampl L q b (weylPauliZ a) * V = V * ampl L q b (weylPauliZ a) := by
  ext x y
  rw [ampl_weylPauliZ_mul_apply, mul_ampl_weylPauliZ_apply]
  by_cases h : ∀ v, v ∉ A → x.1 v = y.1 v
  · have hsum : ∑ p, a p * codeConfigBits x.1 p = ∑ p, a p * codeConfigBits y.1 p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 ∈ A
      · rw [ha p hp, zero_mul, zero_mul]
      · change a p * boolToZMod2 (x.1 p.1 p.2) = a p * boolToZMod2 (y.1 p.1 p.2)
        rw [h p.1 hp]
    rw [show pauliPhase a (codeConfigBits x.1) = pauliPhase a (codeConfigBits y.1) by
      unfold pauliPhase; rw [hsum], mul_comm]
  · rw [hV.eq_zero _ _ h, mul_zero, zero_mul]

/-! ## Pauli operators and their commutation signs -/

/-- The Pauli operator with chains `g`: first `Z(g.1)`, then `X(g.2)`. -/
def pauliOp (g : Chains L q) : Op L q := weylPauliX g.2 * weylPauliZ g.1

/-- The commutation sign of two Pauli operators, as a complex number. -/
def sign (g h : Chains L q) : ℂ := pauliPhase g.1 h.2 * pauliPhase h.1 g.2

/-- The matrix of the Pauli operator `g` on the spins and the bath. -/
def U (b : Type) [Fintype b] [DecidableEq b] (g : Chains L q) :
    Matrix (Conf L q × b) (Conf L q × b) ℂ := ampl L q b (pauliOp g)

theorem U_eq (g : Chains L q) :
    U b g = ampl L q b (weylPauliX g.2) * ampl L q b (weylPauliZ g.1) := map_mul _ _ _

theorem ampl_X_add (c c' : BoxSlot3D L q → ZMod 2) :
    ampl L q b (weylPauliX (c + c')) = ampl L q b (weylPauliX c) * ampl L q b (weylPauliX c') := by
  rw [weylPauliX_add, map_mul]

theorem ampl_Z_add (a a' : BoxSlot3D L q → ZMod 2) :
    ampl L q b (weylPauliZ (a + a')) = ampl L q b (weylPauliZ a) * ampl L q b (weylPauliZ a') := by
  rw [weylPauliZ_add, map_mul]

/-- `X(c)` and `Z(a)` commute up to the sign given by the pairing of their chains. -/
theorem ampl_X_mul_ampl_Z (a c : BoxSlot3D L q → ZMod 2) :
    ampl L q b (weylPauliX c) * ampl L q b (weylPauliZ a) =
      pauliPhase a c • (ampl L q b (weylPauliZ a) * ampl L q b (weylPauliX c)) := by
  rw [← map_mul, weylPauliX_mul_weylPauliZ, map_smul, map_mul]

/-- The product of two Pauli operators is a Pauli operator up to a sign. -/
theorem U_add (g h : Chains L q) : U b (g + h) = pauliPhase g.1 h.2 • (U b g * U b h) := by
  rw [U_eq, U_eq, U_eq, Prod.snd_add, Prod.fst_add, ampl_X_add, ampl_Z_add]
  calc ampl L q b (weylPauliX g.2) * ampl L q b (weylPauliX h.2) *
        (ampl L q b (weylPauliZ g.1) * ampl L q b (weylPauliZ h.1))
      = ampl L q b (weylPauliX g.2) *
          (ampl L q b (weylPauliX h.2) * ampl L q b (weylPauliZ g.1)) *
            ampl L q b (weylPauliZ h.1) := by simp only [mul_assoc]
    _ = _ := by
        rw [ampl_X_mul_ampl_Z, mul_smul_comm, smul_mul_assoc]
        simp only [mul_assoc]

theorem U_zero : U b (0 : Chains L q) = 1 := by
  rw [U_eq, Prod.snd_zero, Prod.fst_zero, weylPauliX_zero, weylPauliZ_zero, map_one, one_mul]

theorem star_ampl_X (c : BoxSlot3D L q → ZMod 2) :
    star (ampl L q b (weylPauliX c)) = ampl L q b (weylPauliX c) := by
  rw [← map_star, (weylPauliX_isSelfAdjoint c).star_eq]

theorem star_ampl_Z (a : BoxSlot3D L q → ZMod 2) :
    star (ampl L q b (weylPauliZ a)) = ampl L q b (weylPauliZ a) := by
  rw [← map_star, (weylPauliZ_isSelfAdjoint a).star_eq]

theorem ampl_X_mul_self (c : BoxSlot3D L q → ZMod 2) :
    ampl L q b (weylPauliX c) * ampl L q b (weylPauliX c) = 1 := by
  rw [← map_mul, weylPauliX_sq_eq_one, map_one]

theorem ampl_Z_mul_self (a : BoxSlot3D L q → ZMod 2) :
    ampl L q b (weylPauliZ a) * ampl L q b (weylPauliZ a) = 1 := by
  rw [← map_mul, weylPauliZ_sq_eq_one, map_one]

/-- Pauli operators are unitary. -/
theorem U_mem_unitary (g : Chains L q) :
    U b g ∈ unitary (Matrix (Conf L q × b) (Conf L q × b) ℂ) := by
  rw [U_eq]
  refine mul_mem ?_ ?_
  · rw [Unitary.mem_iff, star_ampl_X, ampl_X_mul_self]
    exact ⟨rfl, rfl⟩
  · rw [Unitary.mem_iff, star_ampl_Z, ampl_Z_mul_self]
    exact ⟨rfl, rfl⟩

theorem sign_mul_self (g h : Chains L q) : sign g h * sign g h = 1 := by
  unfold sign
  rw [mul_mul_mul_comm, pauliPhase_mul_self, pauliPhase_mul_self, one_mul]

theorem star_sign (g h : Chains L q) : star (sign g h) = sign g h := by
  unfold sign
  rw [star_mul', star_pauliPhase, star_pauliPhase]

theorem sign_comm (g h : Chains L q) : sign g h = sign h g := mul_comm _ _

/-- The commutation sign is multiplicative in its first argument. -/
theorem sign_add_left (g g' h : Chains L q) : sign (g + g') h = sign g h * sign g' h := by
  unfold sign
  rw [Prod.fst_add, Prod.snd_add, pauliPhase_add_left, pauliPhase_add_right]
  ring

/-- The commutation sign is multiplicative in its second argument. -/
theorem sign_add_right (g h h' : Chains L q) : sign g (h + h') = sign g h * sign g h' := by
  rw [sign_comm, sign_add_left, sign_comm h, sign_comm h']

theorem sign_eq_one_or (g h : Chains L q) : sign g h = 1 ∨ sign g h = -1 :=
  mul_self_eq_one_iff.1 (sign_mul_self g h)

/-- Two Pauli operators commute up to their commutation sign. -/
theorem U_mul_U (g h : Chains L q) : U b g * U b h = sign g h • (U b h * U b g) := by
  have h₁ := U_add (b := b) g h
  have h₂ := U_add (b := b) h g
  rw [add_comm, h₁] at h₂
  have h₃ := congrArg (fun M => pauliPhase g.1 h.2 • M) h₂
  simp only [smul_smul, pauliPhase_mul_self, one_smul] at h₃
  exact h₃

/-- A Pauli operator commutes with an operator that acts on a region where its chains vanish. -/
theorem ActsOn.U_mul {A : Finset (Box3D L)} {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : ActsOn A V) {g : Chains L q} (h₁ : ∀ p, p.1 ∈ A → g.1 p = 0)
    (h₂ : ∀ p, p.1 ∈ A → g.2 p = 0) : U b g * V = V * U b g := by
  rw [U_eq, mul_assoc, hV.weylPauliZ_mul h₁, ← mul_assoc, hV.weylPauliX_mul h₂, mul_assoc]

end SharedBath.CouplingPauli
