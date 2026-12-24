import SharedBath.CouplingModel
import SharedBath.Cutoff
import SharedBath.TraceNorm

/-!
# The syndrome model of a coupling with fields

The bounded contacts of a coupling with fields are decomposed into their Pauli components, as in
`exists_couplingModel`. A field contact acts on the spins and on the finite-dimensional part of the
bath as `P j ⊗ D j`, where `P j` is a Pauli string. It commutes with all Pauli operators up to
signs, so it flips a fixed set of checks as well. The memory, the bath Hamiltonian, the Pauli
components of the bounded contacts and the operators `P j ⊗ D j` therefore form a `SyndromeModel`
(`exists_fieldCouplingModel`). If the terms `P j ⊗ D j` are multiplied by the fields with a cutoff,
then the Hamiltonian of the model is `FieldCoupling.cutoffHamiltonian`.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace FieldCouplingModel

open CouplingPauli CouplingChecks CouplingModel

/-! ## Labels -/

/-- The number of elements with a property in the first summand is at most the total number. -/
theorem card_filter_inl_le {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun i => p (.inl i)).card ≤ (Finset.univ.filter p).card :=
  Finset.card_le_card_of_injOn Sum.inl (fun i hi => by simpa using hi) Sum.inl_injective.injOn

/-- The number of elements with a property in the second summand is at most the total number. -/
theorem card_filter_inr_le {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun i => p (.inr i)).card ≤ (Finset.univ.filter p).card :=
  Finset.card_le_card_of_injOn Sum.inr (fun i hi => by simpa using hi) Sum.inr_injective.injOn

/-- The number of elements with a property is the sum of the numbers for the two summands. -/
theorem card_filter_sum {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun i => p (.inl i)).card +
        (Finset.univ.filter fun i => p (.inr i)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

/-- A label family together with one Pauli operator for each `j : κ`, where the operator `j` is
supported in the cube assigned to the contact `inr j`. -/
def sumFamily {L q : ℕ} {Λ₁ ι κ : Type} [Fintype Λ₁] [Fintype ι] [Fintype κ] {R D d₀ : ℕ}
    (L₁ : LabelFamily L q Λ₁ R D) (corner : ι ⊕ κ → Box3D L) (side : ι ⊕ κ → ℕ)
    (one_le_side : ∀ i, 1 ≤ side i) (side_le : ∀ i, side i ≤ R) (string : κ → Chains L q)
    (supported : ∀ j p, (string j).1 p ≠ 0 ∨ (string j).2 p ≠ 0 →
      p.1 ∈ boxCube (corner (.inr j)) (side (.inr j)))
    (multiplicity : ∀ x : Box3D L,
      (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀) :
    LabelFamily L q (Λ₁ ⊕ κ) R (D + d₀) where
  corner := Sum.elim L₁.corner fun j => corner (.inr j)
  chain := Sum.elim L₁.chain string
  supported := by
    rintro (ℓ | j) p hp
    · exact L₁.supported ℓ p hp
    · exact boxCube_subset _ (side_le _) (supported j p hp)
  multiplicity x := by
    rw [card_filter_sum]
    refine Nat.add_le_add (L₁.multiplicity x) (le_trans (Finset.card_le_card fun j hj => ?_)
      ((card_filter_inr_le fun i => x ∈ boxCube (corner i) (side i)).trans (multiplicity x)))
    have hj' : corner (.inr j) = x := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hj']
    exact corner_mem_boxCube _ (one_le_side _)

/-! ## A syndrome model with further terms -/

section AddTerms

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

omit [Fintype Λ₁] [Fintype Λ₂] in
/-- The model `M` with the further terms `W j`. The flip sets and signs of all terms are those of
`S`, which agree with those of `M` on the terms of `M`. -/
def addTerms (M : SyndromeModel n I Λ₁ Γ) (S : SyndromeData I (Λ₁ ⊕ Λ₂) Γ)
    (hmask : ∀ ℓ, M.mask ℓ = S.mask (.inl ℓ)) (hsyn : M.syn = S.syn)
    (hsgn : ∀ g ℓ, M.sgn g ℓ = S.sgn g (.inl ℓ)) (W : Λ₂ → Matrix n n ℂ)
    (hW : ∀ j, (W j).IsHermitian)
    (hWP : ∀ j s, W j * M.P s = M.P (s ∆ S.mask (.inr j)) * W j)
    (hWU : ∀ g j, W j * M.U g = (S.sgn g (.inr j) : ℂ) • (M.U g * W j))
    (hS : ∀ g j, S.sgn g (.inr j) = 1 ∨ S.sgn g (.inr j) = -1) :
    SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ where
  toSyndromeData := S
  P := M.P
  K := M.K
  V := Sum.elim M.V W
  U := M.U
  P_hermitian := M.P_hermitian
  P_mul := M.P_mul
  P_sum := M.P_sum
  P_realizable s hs := hsyn ▸ M.P_realizable s hs
  K_hermitian := M.K_hermitian
  K_mul_P := M.K_mul_P
  V_hermitian := by
    rintro (ℓ | j)
    · exact M.V_hermitian ℓ
    · exact hW j
  V_mul_P := by
    rintro (ℓ | j) s
    · exact hmask ℓ ▸ M.V_mul_P ℓ s
    · exact hWP j s
  U_unitary := M.U_unitary
  K_mul_U := M.K_mul_U
  P_mul_U g s := hsyn ▸ M.P_mul_U g s
  V_mul_U := by
    rintro g (ℓ | j)
    · exact hsgn g ℓ ▸ M.V_mul_U g ℓ
    · exact hWU g j
  sgn_eq := by
    rintro g (ℓ | j)
    · exact hsgn g ℓ ▸ M.sgn_eq g ℓ
    · exact hS g j

/-- The Hamiltonian of a syndrome model that is coupled to modes. -/
theorem withFields_H (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O)
    (u : Λ₂ → r → ℝ) :
    (M.withFields F u).H = (M.H0 + M.K + ∑ ℓ, M.V (.inl ℓ)) ⊗ₖ (1 : Matrix O O ℂ) +
      (1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal (fun ν => (F.energy ν : ℂ)) +
      ∑ j, M.V (.inr j) ⊗ₖ F.field (u j) := by
  have hsum : ∀ {σ : Type} [Fintype σ] (A : σ → Matrix n n ℂ),
      (∑ s, A s) ⊗ₖ (1 : Matrix O O ℂ) = ∑ s, A s ⊗ₖ (1 : Matrix O O ℂ) := by
    intro σ _ A
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have h0 : (M.withFields F u).H0 = M.H0 ⊗ₖ (1 : Matrix O O ℂ) := by
    rw [SyndromeModel.H0, SyndromeModel.H0, hsum]
    exact Finset.sum_congr rfl fun s _ => (Matrix.smul_kronecker _ _ _).symm
  have hV : ∑ ℓ, (M.withFields F u).V ℓ =
      ∑ ℓ, M.V (.inl ℓ) ⊗ₖ (1 : Matrix O O ℂ) + ∑ j, M.V (.inr j) ⊗ₖ F.field (u j) :=
    Fintype.sum_sum_type _
  have hK : (M.withFields F u).K = M.K ⊗ₖ (1 : Matrix O O ℂ) +
      (1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal (fun ν => (F.energy ν : ℂ)) := rfl
  rw [SyndromeModel.H, h0, hV, hK, Matrix.add_kronecker, Matrix.add_kronecker, hsum]
  abel

end AddTerms

/-! ## The Pauli strings of the field contacts -/

section Strings

variable {k : ℕ} {b : Type} [Fintype b] [DecidableEq b]

/-- A Pauli string times an operator on the bath, as a product of a Pauli operator and an operator
on the bath. -/
theorem string_kronecker_eq (θ : ℂ) (g : PauliChain k) (D : Matrix b b ℂ) :
    (θ • pauli g) ⊗ₖ D = θ • (U b g * ((1 : Matrix (Spins k) (Spins k) ℂ) ⊗ₖ D)) := by
  rw [U, ampl_pauliOp, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.smul_kronecker]

/-- If `x` commutes with `z` up to the scalar `σ`, and `y` commutes with `z`, then `θ • (x * y)`
commutes with `z` up to the scalar `σ`. -/
theorem smul_mul_mul_eq {A : Type*} [Ring A] [Algebra ℂ A] {x y z : A} {σ : ℂ} (θ : ℂ)
    (hx : x * z = σ • (z * x)) (hy : y * z = z * y) :
    (θ • (x * y)) * z = σ • (z * (θ • (x * y))) := by
  rw [smul_mul_assoc, mul_assoc, hy, ← mul_assoc, hx, smul_mul_assoc, mul_smul_comm, smul_comm,
    mul_assoc]

/-- A Pauli string times an operator on the bath commutes with the Pauli operators up to signs. -/
theorem string_mul_U (θ : ℂ) (g : PauliChain k) (D : Matrix b b ℂ) (h : PauliChain k) :
    ((θ • pauli g) ⊗ₖ D) * U b h = sign g h • (U b h * ((θ • pauli g) ⊗ₖ D)) := by
  rw [string_kronecker_eq]
  exact smul_mul_mul_eq θ (U_mul_U g h) (one_kronecker_mul_ampl D _)

open scoped Matrix.Norms.L2Operator in
/-- The norm of a unitary matrix times a phase and a contraction is at most one. -/
theorem norm_smul_unitary_mul_le {n : Type*} [Fintype n] [DecidableEq n] {θ : ℂ} (hθ : ‖θ‖ = 1)
    {W V : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ)) (hV : ‖V‖ ≤ 1) :
    ‖θ • (W * V)‖ ≤ 1 := by
  rwa [norm_smul, hθ, one_mul, CStarRing.norm_mem_unitary_mul _ hW]

open scoped Matrix.Norms.L2Operator in
/-- A Pauli string times a contraction on the bath is a contraction. -/
theorem norm_string_le {θ : ℂ} (hθ : ‖θ‖ = 1) (g : PauliChain k) {D : Matrix b b ℂ}
    (hD : ‖D‖ ≤ 1) : ‖(θ • pauli g) ⊗ₖ D‖ ≤ 1 := by
  rw [string_kronecker_eq]
  exact norm_smul_unitary_mul_le hθ (U_mem_unitary g)
    ((TraceNorm.norm_one_kronecker_le D).trans hD)

/-- A Pauli string times an operator on the bath flips the checks in the flip set of the string. -/
theorem string_mul_Psyn (θ : ℂ) (g : PauliChain k) (D : Matrix b b ℂ) (s : Finset (Check k)) :
    ((θ • pauli g) ⊗ₖ D) * (Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ)) =
      (Psyn k (boolSyndrome (s ∆ flipSet k g)) ⊗ₖ (1 : Matrix b b ℂ)) *
        ((θ • pauli g) ⊗ₖ D) :=
  mul_proj (bdlLocalDescriptor_validDescriptorField k) (string_mul_U θ g D) s

/-- The commutation sign of a Pauli string times an operator on the bath with a Pauli operator. -/
theorem string_mul_pauli (θ : ℂ) (g : PauliChain k) (D : Matrix b b ℂ) (h : PauliChain k) :
    ((θ • pauli g) ⊗ₖ D) * (pauli h ⊗ₖ (1 : Matrix b b ℂ)) =
      (pauliSign g h : ℂ) •
        ((pauli h ⊗ₖ (1 : Matrix b b ℂ)) * ((θ • pauli g) ⊗ₖ D)) := by
  have h1 := string_mul_U θ g D h
  rw [← coe_realSign, U, ampl_pauliOp] at h1
  exact h1

/-- The commutation sign of two Pauli operators is `1` or `-1`. -/
theorem pauliSign_eq_or (g h : PauliChain k) : pauliSign g h = 1 ∨ pauliSign g h = -1 := by
  unfold pauliSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Strings

/-! ## The bounded contacts -/

section Bounded

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] {R d₀ : ℕ}

seal bdlBoxSide in
/-- The bounded contacts of a coupling with fields form a coupling. -/
def boundedCoupling (c : FieldCoupling k b ι κ r R d₀) : Coupling k b ι R d₀ where
  HB := c.HB
  HB_hermitian := c.HB_hermitian
  V := c.V
  V_hermitian := c.V_hermitian
  corner i := c.corner (.inl i)
  side i := c.side (.inl i)
  one_le_side _ := c.one_le_side _
  side_le _ := c.side_le _
  supported := c.V_supported
  multiplicity x := (card_filter_inl_le fun i => x ∈ boxCube (c.corner i) (c.side i)).trans
    (c.multiplicity x)

/-- The Hamiltonian of the bounded contacts is the part of the Hamiltonian that does not act on the
modes. -/
theorem hamiltonian_boundedCoupling (c : FieldCoupling k b ι κ r R d₀) :
    (boundedCoupling c).hamiltonian = c.boundedPart := rfl

end Bounded

/-! ## All contacts -/

section Contacts

variable {k : ℕ} {b ι κ r Λ₁ : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ]
  [Fintype Λ₁] {R d₀ D : ℕ} (c : FieldCoupling k b ι κ r R d₀)
  (L₁ : LabelFamily (sideLength k) qCodeBDL Λ₁ R D)

/-- The labels of a family together with the Pauli strings of the field contacts. -/
def contactLabels : LabelFamily (sideLength k) qCodeBDL (Λ₁ ⊕ κ) R (D + d₀) :=
  sumFamily L₁ c.corner c.side c.one_le_side c.side_le c.string
    (fun j => (c.string_supported j).mem) c.multiplicity

/-! The flip sets and signs of the labels in the two summands: those of the given family, and those
of the Pauli strings. -/

theorem mask_contactLabels_inl (ℓ : Λ₁) :
    (contactLabels c L₁).data.mask (.inl ℓ) = L₁.data.mask ℓ := rfl

theorem mask_contactLabels_inr (j : κ) :
    (contactLabels c L₁).data.mask (.inr j) = flipSet k (c.string j) := rfl

theorem syn_contactLabels : (contactLabels c L₁).data.syn = L₁.data.syn := rfl

theorem sgn_contactLabels_inl (g : PauliChain k) (ℓ : Λ₁) :
    (contactLabels c L₁).data.sgn g (.inl ℓ) = L₁.data.sgn g ℓ := rfl

theorem sgn_contactLabels_inr (g : PauliChain k) (j : κ) :
    (contactLabels c L₁).data.sgn g (.inr j) = pauliSign (c.string j) g := rfl

/-- The operator `P j ⊗ D j` of a field contact is self-adjoint. -/
theorem contact_isHermitian (j : κ) : (c.P j ⊗ₖ c.D j).IsHermitian := by
  have h : (c.P j)ᴴ = c.P j := (c.P_hermitian j).eq
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (c.D_hermitian j).eq, h]

variable {c L₁} {M₁ : SyndromeModel (Spins k × b) (Check k) Λ₁ (PauliChain k)}

/-- The operator `P j ⊗ D j` flips the checks in the flip set of the string `P j`. -/
theorem contact_mul_P (hP : ∀ s, M₁.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ)) (j : κ)
    (s : Finset (Check k)) :
    (c.P j ⊗ₖ c.D j) * M₁.P s =
      M₁.P (s ∆ (contactLabels c L₁).data.mask (.inr j)) * (c.P j ⊗ₖ c.D j) := by
  rw [mask_contactLabels_inr, hP, hP]
  exact string_mul_Psyn (c.phase j) (c.string j) (c.D j) s

/-- The operator `P j ⊗ D j` commutes with a Pauli operator up to the commutation sign of the string
`P j`. -/
theorem contact_mul_U (hU : ∀ g, M₁.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) (g : PauliChain k)
    (j : κ) : (c.P j ⊗ₖ c.D j) * M₁.U g =
      ((contactLabels c L₁).data.sgn g (.inr j) : ℂ) • (M₁.U g * (c.P j ⊗ₖ c.D j)) := by
  rw [sgn_contactLabels_inr, hU]
  exact string_mul_pauli (c.phase j) (c.string j) (c.D j) g

/-- The model of the bounded contacts together with the terms `P j ⊗ D j` of the field contacts. -/
def contactModel (hL : M₁.toSyndromeData = L₁.data)
    (hP : ∀ s, M₁.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M₁.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) :
    SyndromeModel (Spins k × b) (Check k) (Λ₁ ⊕ κ) (PauliChain k) :=
  addTerms M₁ (contactLabels c L₁).data (fun ℓ => by rw [hL, mask_contactLabels_inl])
    (by rw [hL, syn_contactLabels]) (fun g ℓ => by rw [hL, sgn_contactLabels_inl])
    (fun j => c.P j ⊗ₖ c.D j) (contact_isHermitian c) (contact_mul_P hP) (contact_mul_U hU)
    (fun g j => by rw [sgn_contactLabels_inr]; exact pauliSign_eq_or _ _)

/-- The Hamiltonian of the model that is coupled to the modes with a cutoff. -/
theorem contactModel_withFields_H [Fintype r] [DecidableEq r] (hL : M₁.toSyndromeData = L₁.data)
    (hP : ∀ s, M₁.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M₁.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) (hH : M₁.H = c.boundedPart) (d : ℕ) :
    ((contactModel (c := c) hL hP hU).withFields (tentModes d c.ω c.ω_pos) c.u).H =
      c.cutoffHamiltonian d := by
  have h1 : (contactModel (c := c) hL hP hU).H0 + (contactModel (c := c) hL hP hU).K +
      ∑ ℓ, (contactModel (c := c) hL hP hU).V (.inl ℓ) = c.boundedPart := hH
  rw [withFields_H, h1]
  rfl

end Contacts

open scoped Matrix.Norms.L2Operator in
/-- The memory, the bath Hamiltonian, the Pauli components of the bounded contacts and the operators
`P j ⊗ D j` of the field contacts form a syndrome model. All terms are supported in cubes of side
`R`, and at most `labelBound R d₀ + d₀` of them have the same corner. The norms of the Pauli
components are bounded by every common bound of the norms of the bounded contacts, and the operators
`P j ⊗ D j` are contractions. The coupling to the modes with the cutoff `d` gives the Hamiltonian
`c.cutoffHamiltonian d`. -/
theorem exists_fieldCouplingModel {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι]
    [Fintype κ] [Fintype r] [DecidableEq r] {R d₀ : ℕ} (c : FieldCoupling k b ι κ r R d₀) :
    ∃ (Λ₁ : Type) (_ : Fintype Λ₁)
      (L : LabelFamily (sideLength k) qCodeBDL (Λ₁ ⊕ κ) R (labelBound R d₀ + d₀))
      (M : SyndromeModel (Spins k × b) (Check k) (Λ₁ ⊕ κ) (PauliChain k)),
      M.toSyndromeData = L.data ∧
      (∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ)) ∧
      (∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) ∧
      (∀ J, (∀ i, ‖c.V i‖ ≤ J) → ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J) ∧
      (∀ j, ‖M.V (.inr j)‖ ≤ 1) ∧
      ∀ d : ℕ, (M.withFields (tentModes d c.ω c.ω_pos) c.u).H = c.cutoffHamiltonian d := by
  obtain ⟨Λ₁, _, L₁, M₁, hL, hH, hP, hU, hV⟩ := exists_couplingModel (boundedCoupling c)
  exact ⟨Λ₁, inferInstance, contactLabels c L₁, contactModel hL hP hU, rfl, hP, hU, hV,
    fun j => norm_string_le (c.norm_phase j) (c.string j) (c.norm_D_le j),
    contactModel_withFields_H hL hP hU (hH.trans (hamiltonian_boundedCoupling c))⟩

end FieldCouplingModel

end SharedBath
