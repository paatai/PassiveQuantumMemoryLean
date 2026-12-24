import SharedBath.Bath
import SharedBath.Labels
import SharedBath.CouplingAverage
import SharedBath.CouplingChecks

/-!
# The Pauli decomposition of the couplings

Each local perturbation `V i` acts on the spins of a cube `A i` and on the bath. It is the sum of
its Pauli components, which are labelled by the pairs of chains on the slots of `A i`. A component
commutes with all Pauli operators up to signs, so it flips a fixed set of checks. The memory, the
bath Hamiltonian and all these components therefore form a `SyndromeModel`
(`exists_couplingModel`). At most `labelBound R d₀` components have the same smallest corner.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder

/-- The bound on the number of Pauli components with a given corner. -/
def labelBound (R d₀ : ℕ) : ℕ := d₀ * 4 ^ (qCodeBDL * R ^ 3)

namespace CouplingModel

open CouplingPauli CouplingAverage CouplingChecks

variable {L q : ℕ} {b : Type} [Fintype b] [DecidableEq b]

/-! ## Counting labels -/

/-- A cube of side `r` has at most `r ^ 3` sites. -/
theorem card_boxCube_le (x : Box3D L) (r : ℕ) : (boxCube x r).card ≤ r ^ 3 := by
  have h : (boxCube x r).card ≤ (Fintype.piFinset fun _ : Fin 3 => Finset.range r).card := by
    refine Finset.card_le_card_of_injOn (fun y i => (y i).val - (x i).val) ?_ ?_
    · intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_)
      have := hy' i
      dsimp only
      omega
    · intro y hy z hz hyz
      have hy' := (Finset.mem_filter.1 hy).2
      have hz' := (Finset.mem_filter.1 hz).2
      funext i
      have h₁ := hy' i
      have h₂ := hz' i
      have h₃ : (y i).val - (x i).val = (z i).val - (x i).val := congrFun hyz i
      exact Fin.ext (by omega)
  refine h.trans_eq ?_
  rw [Fintype.card_piFinset_const, Finset.card_range]

/-- There are `4 ^ (q |A|)` pairs of chains on the slots at the sites of `A`. -/
theorem card_localChains (A : Finset (Box3D L)) :
    Fintype.card (LocalChains A q) = 4 ^ (q * A.card) := by
  have h : Fintype.card (Slot A q) = q * A.card := by
    rw [Fintype.card_subtype]
    have h' : (Finset.univ.filter fun p : BoxSlot3D L q => p.1 ∈ A) = A ×ˢ Finset.univ := by
      ext p
      simp
    rw [h', Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, h, ← mul_pow]
  norm_num

/-- A cube of positive side contains its smallest corner. -/
theorem corner_mem_boxCube (x : Box3D L) {r : ℕ} (hr : 1 ≤ r) : x ∈ boxCube x r :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => ⟨le_rfl, by omega⟩⟩

theorem boxCube_subset (x : Box3D L) {r r' : ℕ} (h : r ≤ r') : boxCube x r ⊆ boxCube x r' := by
  intro y hy
  have hy' := (Finset.mem_filter.1 hy).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ⟨(hy' i).1, ?_⟩⟩
  have := (hy' i).2
  omega

/-- The cubes with a given smallest corner carry at most `d₀ * 4 ^ (q * R ^ 3)` pairs of chains. -/
theorem card_filter_corner_le {ι : Type} [Fintype ι] {R d₀ : ℕ} (corner : ι → Box3D L)
    (side : ι → ℕ) (one_le_side : ∀ i, 1 ≤ side i) (side_le : ∀ i, side i ≤ R)
    (multiplicity : ∀ x : Box3D L,
      (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀) (x : Box3D L) :
    (Finset.univ.filter fun ℓ : Σ i, LocalChains (boxCube (corner i) (side i)) q =>
      corner ℓ.1 = x).card ≤ d₀ * 4 ^ (q * R ^ 3) := by
  have h : (Finset.univ.filter fun ℓ : Σ i, LocalChains (boxCube (corner i) (side i)) q =>
      corner ℓ.1 = x) = (Finset.univ.filter fun i => corner i = x).sigma fun _ => Finset.univ := by
    ext ℓ
    simp
  have hsub : (Finset.univ.filter fun i => corner i = x) ⊆
      Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i) := by
    intro i hi
    have hi' : corner i = x := (Finset.mem_filter.1 hi).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hi']
    exact corner_mem_boxCube _ (one_le_side i)
  have hcard : ∀ i, Fintype.card (LocalChains (boxCube (corner i) (side i)) q) ≤
      4 ^ (q * R ^ 3) := by
    intro i
    rw [card_localChains]
    refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left q ?_)
    exact (card_boxCube_le _ _).trans (Nat.pow_le_pow_left (side_le i) 3)
  rw [h, Finset.card_sigma]
  calc ∑ i ∈ Finset.univ.filter fun i => corner i = x,
        (Finset.univ : Finset (LocalChains (boxCube (corner i) (side i)) q)).card
      ≤ ∑ i ∈ Finset.univ.filter fun i => corner i = x, 4 ^ (q * R ^ 3) :=
        Finset.sum_le_sum fun i _ => hcard i
    _ = (Finset.univ.filter fun i => corner i = x).card * 4 ^ (q * R ^ 3) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ d₀ * 4 ^ (q * R ^ 3) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (multiplicity x))

/-- The family of all Pauli operators on a finite family of cubes. -/
def labelFamily {ι : Type} [Fintype ι] {R d₀ : ℕ} (corner : ι → Box3D L) (side : ι → ℕ)
    (one_le_side : ∀ i, 1 ≤ side i) (side_le : ∀ i, side i ≤ R)
    (multiplicity : ∀ x : Box3D L,
      (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀) :
    LabelFamily L q (Σ i, LocalChains (boxCube (corner i) (side i)) q) R
      (d₀ * 4 ^ (q * R ^ 3)) where
  corner ℓ := corner ℓ.1
  chain ℓ := extend _ ℓ.2
  supported ℓ p hp := by
    by_contra h
    have h' : p.1 ∉ boxCube (corner ℓ.1) (side ℓ.1) :=
      fun hmem => h (boxCube_subset _ (side_le ℓ.1) hmem)
    exact hp.elim (fun h₁ => h₁ (extendChain_of_notMem _ _ h'))
      fun h₂ => h₂ (extendChain_of_notMem _ _ h')
  multiplicity := card_filter_corner_le corner side one_le_side side_le multiplicity

/-! ## The syndrome model -/

/-- The commutation sign of two Pauli operators, as a real number. -/
def realSign (g h : Chains L q) : ℝ :=
  if ∑ p, g.1 p * h.2 p + ∑ p, g.2 p * h.1 p = 0 then 1 else -1

/-- The real and the complex commutation sign agree. -/
theorem coe_realSign (g h : Chains L q) : (realSign g h : ℂ) = sign g h := by
  have h' : ∑ p, h.1 p * g.2 p = ∑ p, g.2 p * h.1 p :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  unfold realSign sign pauliPhase
  rw [h', ← zmod2_sign_add]
  split_ifs
  · exact Complex.ofReal_one
  · rw [Complex.ofReal_neg, Complex.ofReal_one]

/-- The syndrome model formed by the checks of a CSS code, a self-adjoint matrix `K` that commutes
with all operators on the spins, and self-adjoint matrices `V ℓ` with the commutation signs of the
Pauli operators `chain ℓ`. -/
def model {r₀ m : ℕ} {ω : Box3D L → LocalCSSDescriptor q r₀ m} (hω : ValidDescriptorField ω)
    {Λ : Type} (chain : Λ → Chains L q) (V : Λ → Matrix (Conf L q × b) (Conf L q × b) ℂ)
    (hV : ∀ ℓ, (V ℓ).IsHermitian)
    (hVU : ∀ ℓ h, V ℓ * U b h = sign (chain ℓ) h • (U b h * V ℓ))
    (K : Matrix (Conf L q × b) (Conf L q × b) ℂ) (hK : K.IsHermitian)
    (hKA : ∀ T : Op L q, K * ampl L q b T = ampl L q b T * K) :
    SyndromeModel (Conf L q × b) (StaticCSSCheckIdx L q m) Λ (Chains L q) where
  mask ℓ := flips ω (chain ℓ)
  syn g := flips ω g
  sgn g ℓ := realSign (chain ℓ) g
  P s := proj (staticCSSSystem ω hω) b s
  K := K
  V := V
  U g := U b g
  P_hermitian := proj_isHermitian _
  P_mul := proj_mul_proj _
  P_sum := sum_proj _
  P_realizable _ hs := exists_flips_eq hω hs
  K_hermitian := hK
  K_mul_P _ := hKA _
  V_hermitian := hV
  V_mul_P ℓ s := mul_proj hω (hVU ℓ) s
  U_unitary g := Unitary.star_mul_self_of_mem (U_mem_unitary g)
  K_mul_U _ := hKA _
  P_mul_U g s := by
    have h := mul_proj hω (fun h => U_mul_U (b := b) g h) (s ∆ flips ω g)
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot] at h
    exact h.symm
  V_mul_U g ℓ := by
    rw [coe_realSign]
    exact hVU ℓ g
  sgn_eq g ℓ := by
    unfold realSign
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## The couplings -/

omit [Fintype b] [DecidableEq b] in
/-- A matrix that is supported on `A` and the bath acts on the spins in `A` and on the bath. -/
theorem actsOn_of_supportedOn {k : ℕ} {A : Finset (Site k)}
    {V : Matrix (Spins k × b) (Spins k × b) ℂ} (hV : SupportedOn A V) :
    ActsOn (L := sideLength k) (q := qCodeBDL) A V := by
  obtain ⟨V₀, hV⟩ := hV
  refine ⟨fun x y hxy => ?_, fun x y x' y' hxy hxy' hx hy hβ hβ' => ?_⟩
  · exact (hV x.1 y.1 x.2 y.2).trans (ite_eq_right hxy)
  · have h₁ : (fun v : A => x.1 v) = fun v : A => x'.1 v := funext fun v => hx v v.2
    have h₂ : (fun v : A => y.1 v) = fun v : A => y'.1 v := funext fun v => hy v v.2
    refine (hV x.1 y.1 x.2 y.2).trans (Eq.trans ?_ (hV x'.1 y'.1 x'.2 y'.2).symm)
    rw [ite_eq_left hxy, ite_eq_left hxy', h₁, h₂, hβ, hβ']

/-- An operator on the bath commutes with all operators on the spins. -/
theorem one_kronecker_mul_ampl (B : Matrix b b ℂ) (T : Op L q) :
    ((1 : Matrix (Conf L q) (Conf L q) ℂ) ⊗ₖ B) * ampl L q b T =
      ampl L q b T * ((1 : Matrix (Conf L q) (Conf L q) ℂ) ⊗ₖ B) := by
  rw [ampl_apply, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    one_mul, mul_one]

omit [Fintype b] [DecidableEq b] in
/-- A self-adjoint operator on the bath is self-adjoint on the spins and the bath. -/
theorem one_kronecker_isHermitian {B : Matrix b b ℂ} (hB : B.IsHermitian) :
    ((1 : Matrix (Conf L q) (Conf L q) ℂ) ⊗ₖ B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB.eq]

/-- The Pauli operators of the model are the matrices `pauli g ⊗ 1`. -/
theorem ampl_pauliOp {k : ℕ} (g : PauliChain k) :
    ampl (sideLength k) qCodeBDL b (pauliOp g) = pauli g ⊗ₖ (1 : Matrix b b ℂ) := by
  rw [ampl_apply, pauliOp, map_mul]
  rfl

/-- The Hamiltonian of the memory is the sum of all check projections. -/
theorem ampl_sum_checkProj (k : ℕ) :
    ampl (sideLength k) qCodeBDL b (∑ j, staticCSSCheckProj (bdlLocalDescriptor k) j) =
      H0 k ⊗ₖ (1 : Matrix b b ℂ) := by
  rw [ampl_apply, map_sum]
  rfl

end CouplingModel

open CouplingPauli CouplingAverage CouplingChecks CouplingModel

open scoped Matrix.Norms.L2Operator in
/-- The memory, the bath Hamiltonian and the Pauli components of the local perturbations form a
syndrome model with Hamiltonian `c.hamiltonian`. The components are supported in cubes of side `R`,
at most `labelBound R d₀` of them have the same corner, and their norms are bounded by every common
bound of the norms of the perturbations. -/
theorem exists_couplingModel {k : ℕ} {b ι : Type} [Fintype b] [DecidableEq b] [Fintype ι]
    {R d₀ : ℕ} (c : Coupling k b ι R d₀) :
    ∃ (Λ : Type) (_ : Fintype Λ) (L : LabelFamily (sideLength k) qCodeBDL Λ R (labelBound R d₀))
      (M : SyndromeModel (Spins k × b) (Check k) Λ (PauliChain k)),
      M.toSyndromeData = L.data ∧ M.H = c.hamiltonian ∧
      (∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ)) ∧
      (∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) ∧
      ∀ J, (∀ i, ‖c.V i‖ ≤ J) → ∀ ℓ, ‖M.V ℓ‖ ≤ J := by
  let F := labelFamily (q := qCodeBDL) c.corner c.side c.one_le_side c.side_le c.multiplicity
  have hV : ∀ i, ActsOn (L := sideLength k) (q := qCodeBDL)
      (boxCube (c.corner i) (c.side i)) (c.V i) := fun i => actsOn_of_supportedOn (c.supported i)
  let M := model (b := b) (bdlLocalDescriptor_validDescriptorField k) F.chain
    (fun ℓ => component _ (c.V ℓ.1) ℓ.2) (fun ℓ => component_isHermitian _ (c.V_hermitian ℓ.1) ℓ.2)
    (fun ℓ h => component_mul_U (hV ℓ.1) ℓ.2 h) (1 ⊗ₖ c.HB)
    (one_kronecker_isHermitian c.HB_hermitian) (one_kronecker_mul_ampl c.HB)
  refine ⟨_, inferInstance, F, M, rfl, ?_, fun s => rfl, ampl_pauliOp, fun J hJ ℓ => ?_⟩
  · have h₀ : M.H0 = H0 k ⊗ₖ (1 : Matrix b b ℂ) :=
      (sum_card_smul_proj _ fun _ => rfl).trans (ampl_sum_checkProj k)
    have h₁ : ∑ ℓ, M.V ℓ = ∑ i, c.V i :=
      (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun i _ => sum_component _ (c.V i))
    unfold SyndromeModel.H Coupling.hamiltonian
    rw [h₀, h₁]
    rfl
  · exact (norm_component_le _ _ _).trans (hJ ℓ.1)

end SharedBath
