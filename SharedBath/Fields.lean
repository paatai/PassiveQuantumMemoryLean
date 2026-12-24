import SharedBath.Channel
import SharedBath.Labels
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A bath with harmonic modes

This file defines the objects of Theorem 3 of the note. The bath is `B ⊗ F`, where `B = ℂ^b` and `F`
is the space of finitely many harmonic modes, indexed by `r`. A vector of the occupation number
basis of `F` is a function `ν : r → ℕ`, and `F = ℓ²(r → ℕ)`.

* `FieldCoupling` contains the data of the Hamiltonian
  `H = H₀ + H_B + ∑ i, V i + H_f + ∑ i, P i ⊗ D i ⊗ X i`, with `H_f = ∑ s, ω s • a_s† a_s` and
  `X i = ∑ s, u i s • (a_s + a_s†)`.
* `FieldCoupling.hamiltonian` is this Hamiltonian, as an unbounded operator. It is the closure of
  the operator on the finite-particle vectors.
* `Eigenbasis` is an orthonormal basis of eigenvectors of such an operator. The time evolution
  `e^{-itH}` and the Gibbs state are defined by their action on an eigenbasis. The Hamiltonian is
  self-adjoint and has an eigenbasis, see `FieldCoupling.exists_eigenbasis`.
* `fieldStorageChannel` is the storage channel `N_t`, which traces out the modes as well.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Kronecker Matrix ENNReal InnerProductSpace InnerProduct Matrix.Norms.L2Operator lp

/-! ## Harmonic modes -/

section Modes

variable {r : Type} [DecidableEq r]

/-- The finite-particle vectors of the modes: finite combinations of the vectors `|ν⟩` of the
occupation number basis, where `ν s` is the occupation number of the mode `s`. -/
abbrev FiniteParticle (r : Type) : Type := (r → ℕ) →₀ ℂ

/-- The annihilation operator of the mode `s`: `a_s |ν⟩ = √(ν s) |ν - e_s⟩`. -/
def annihilation (s : r) : Module.End ℂ (FiniteParticle r) :=
  Finsupp.linearCombination ℂ fun ν => Finsupp.single (ν - Pi.single s 1) (Real.sqrt (ν s) : ℂ)

/-- The creation operator of the mode `s`: `a_s† |ν⟩ = √(ν s + 1) |ν + e_s⟩`. -/
def creation (s : r) : Module.End ℂ (FiniteParticle r) :=
  Finsupp.linearCombination ℂ fun ν => Finsupp.single (ν + Pi.single s 1) (Real.sqrt (ν s + 1) : ℂ)

/-- The operator `M ⊗ T` on `ℂ^n ⊗ F`, on finite-particle vectors: it maps `|x⟩ ⊗ |ν⟩` to
`∑ y, M y x • |y⟩ ⊗ T |ν⟩`. -/
def tensorOp {n : Type} [Fintype n] (M : Matrix n n ℂ) (T : Module.End ℂ (FiniteParticle r)) :
    Module.End ℂ (n × (r → ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun p =>
    ∑ y, M y p.1 • (T (Finsupp.single p.2 1)).mapDomain (Prod.mk y)

end Modes

/-! ## Couplings with fields -/

seal bdlBoxSide in
/-- The Pauli operator `Z(a) X(b)` with the chains `g = (a, b)` acts only on the spins at the sites
in `A`. -/
structure ChainSupportedOn {k : ℕ} (A : Finset (Site k)) (g : PauliChain k) : Prop where
  mem : ∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ A

seal bdlBoxSide in
/-- The data of the Hamiltonian of Theorem 3. The bounded contacts are the operators `V i`, `i : ι`,
and the field contacts are the operators `P i ⊗ D i ⊗ X i`, `i : κ`. All contacts together are
assigned cubes of side at most `R`, such that a site lies in at most `d₀` of them, counting repeated
cubes with multiplicity. -/
structure FieldCoupling (k : ℕ) (b ι κ r : Type) [Fintype b] [DecidableEq b] [Fintype ι]
    [Fintype κ] (R d₀ : ℕ) where
  /-- The Hamiltonian of the finite-dimensional part `B` of the bath, which is arbitrary. -/
  HB : Matrix b b ℂ
  HB_hermitian : HB.IsHermitian
  /-- The bounded contacts. -/
  V : ι → Matrix (Spins k × b) (Spins k × b) ℂ
  V_hermitian : ∀ i, (V i).IsHermitian
  /-- The frequencies of the modes. -/
  ω : r → ℝ
  ω_pos : ∀ s, 0 < ω s
  /-- The real amplitudes `u i s` of the field `X i`. -/
  u : κ → r → ℝ
  /-- The chains and the phase of the Pauli string `P i`. -/
  string : κ → PauliChain k
  phase : κ → ℂ
  norm_phase : ∀ i, ‖phase i‖ = 1
  P_hermitian : ∀ i, (phase i • pauli (string i)).IsHermitian
  /-- The contractions on `B`. -/
  D : κ → Matrix b b ℂ
  D_hermitian : ∀ i, (D i).IsHermitian
  norm_D_le : ∀ i, ‖D i‖ ≤ 1
  /-- The smallest corner of the cube assigned to a contact, a site of the lattice. -/
  corner : ι ⊕ κ → Site k
  /-- The side of the cube assigned to a contact, counted in sites. The cube is cut off at the
  boundary of the lattice. -/
  side : ι ⊕ κ → ℕ
  one_le_side : ∀ i, 1 ≤ side i
  side_le : ∀ i, side i ≤ R
  V_supported : ∀ i, SupportedOn (boxCube (corner (.inl i)) (side (.inl i))) (V i)
  string_supported : ∀ i, ChainSupportedOn (boxCube (corner (.inr i)) (side (.inr i))) (string i)
  multiplicity : ∀ x : Site k,
    (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀

namespace FieldCoupling

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] {R d₀ : ℕ}

/-- The Hermitian Pauli string `P i` on the spins. -/
def P (c : FieldCoupling k b ι κ r R d₀) (i : κ) : Matrix (Spins k) (Spins k) ℂ :=
  c.phase i • pauli (c.string i)

/-- The part `H₀ + H_B + ∑ i, V i` of the Hamiltonian that does not act on the modes. -/
def boundedPart (c : FieldCoupling k b ι κ r R d₀) : Matrix (Spins k × b) (Spins k × b) ℂ :=
  H0 k ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix (Spins k) (Spins k) ℂ) ⊗ₖ c.HB + ∑ i, c.V i

variable [Fintype r] [DecidableEq r]

/-- The Hamiltonian of the modes, `H_f = ∑ s, ω s • a_s† a_s`. -/
def modeHamiltonian (c : FieldCoupling k b ι κ r R d₀) : Module.End ℂ (FiniteParticle r) :=
  ∑ s, (c.ω s : ℂ) • (creation s * annihilation s)

/-- The field `X i = ∑ s, u i s • (a_s + a_s†)`. -/
def field (c : FieldCoupling k b ι κ r R d₀) (i : κ) : Module.End ℂ (FiniteParticle r) :=
  ∑ s, (c.u i s : ℂ) • (annihilation s + creation s)

/-- The Hamiltonian `H = H₀ + H_B + ∑ i, V i + H_f + ∑ i, P i ⊗ D i ⊗ X i` on the finite-particle
vectors. -/
def finiteHamiltonian (c : FieldCoupling k b ι κ r R d₀) :
    Module.End ℂ ((Spins k × b) × (r → ℕ) →₀ ℂ) :=
  tensorOp c.boundedPart 1 + tensorOp 1 c.modeHamiltonian +
    ∑ i, tensorOp (c.P i ⊗ₖ c.D i) (c.field i)

end FieldCoupling

/-! ## The Hamiltonian as an unbounded operator -/

section Unbounded

variable {X : Type} [DecidableEq X]

/-- The inclusion of the finitely supported functions into `ℓ²(X)`. -/
def finiteVectors (X : Type) [DecidableEq X] : (X →₀ ℂ) →ₗ[ℂ] ℓ²(X, ℂ) :=
  Finsupp.linearCombination ℂ fun x => lp.single 2 x (1 : ℂ)

theorem finiteVectors_apply (f : X →₀ ℂ) (x : X) : finiteVectors X f x = f x := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single y a =>
    rw [finiteVectors, Finsupp.linearCombination_single, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply, Finsupp.single_apply]
    by_cases h : y = x
    · subst h; simp
    · simp [h]

theorem finiteVectors_injective : Function.Injective (finiteVectors X) := fun f g h => by
  ext x
  rw [← finiteVectors_apply, ← finiteVectors_apply, h]

/-- The operator `T` on the finitely supported functions, as an operator in `ℓ²(X)` whose domain
consists of these functions. -/
def onFiniteVectors (T : Module.End ℂ (X →₀ ℂ)) : ℓ²(X, ℂ) →ₗ.[ℂ] ℓ²(X, ℂ) where
  domain := LinearMap.range (finiteVectors X)
  toFun := finiteVectors X ∘ₗ T ∘ₗ
    (LinearEquiv.ofInjective (finiteVectors X) finiteVectors_injective).symm.toLinearMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An orthonormal basis of a Hilbert space that consists of eigenvectors of the operator `T`. -/
structure Eigenbasis (T : E →ₗ.[ℂ] E) (I : Type) where
  basis : HilbertBasis I ℂ E
  energy : I → ℝ
  mem_domain : ∀ i, basis i ∈ T.domain
  eigen : ∀ i, T ⟨basis i, mem_domain i⟩ = (energy i : ℂ) • basis i

/-- The bounded operator with `ψ i ↦ v i` for all `i`, for an orthonormal basis `ψ`. It is defined
to be zero if there is no such operator. -/
def boundedExtension {I E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (ψ : HilbertBasis I ℂ E) (v : I → E') : E →L[ℂ] E' :=
  open Classical in if h : ∃ A : E →L[ℂ] E', ∀ i, A (ψ i) = v i then h.choose else 0

namespace Eigenbasis

variable {T : E →ₗ.[ℂ] E} {I : Type}

/-- The time evolution `U_t = e^{-itH}`: the bounded operator with `ψ i ↦ e^{-it E i} • ψ i` for all
eigenvectors `ψ i`. -/
def evolution (e : Eigenbasis T I) (t : ℝ) : E →L[ℂ] E :=
  boundedExtension e.basis fun i => Complex.exp (-(Complex.I * t * e.energy i)) • e.basis i

/-- The Gibbs weight of the eigenvector `ψ i`: `e^{-β E i}` for `β < ∞`. For `β = ∞` it is one if
`E i` is the lowest eigenvalue, and zero otherwise. -/
def gibbsWeight (e : Eigenbasis T I) (β : ℝ≥0∞) (i : I) : ℝ :=
  open Classical in
  if β = ∞ then if e.energy i = ⨅ j, e.energy j then 1 else 0
  else Real.exp (-(β.toReal * e.energy i))

/-- The Gibbs state `ρ = e^{-βH} / Tr e^{-βH}`, and at `β = ∞` the normalized projection onto the
lowest eigenspace: the bounded operator with `ψ i ↦ p i • ψ i`, where the probabilities `p i` are
proportional to the Gibbs weights. -/
def gibbs (e : Eigenbasis T I) (β : ℝ≥0∞) : E →L[ℂ] E :=
  boundedExtension e.basis fun i =>
    ((e.gibbsWeight β i / ∑' j, e.gibbsWeight β j : ℝ) : ℂ) • e.basis i

end Eigenbasis

end Unbounded

/-- The Hamiltonian `H = H₀ + H_B + ∑ i, V i + H_f + ∑ i, P i ⊗ D i ⊗ X i` on
`H_spin ⊗ B ⊗ F = ℓ²((Spins k × b) × (r → ℕ))`: the closure of the operator on the finite-particle
vectors. -/
def FieldCoupling.hamiltonian {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι]
    [Fintype κ] [Fintype r] [DecidableEq r] {R d₀ : ℕ} (c : FieldCoupling k b ι κ r R d₀) :
    ℓ²((Spins k × b) × (r → ℕ), ℂ) →ₗ.[ℂ] ℓ²((Spins k × b) × (r → ℕ), ℂ) :=
  (onFiniteVectors c.finiteHamiltonian).closure

/-! ## The storage channel -/

section Channel

/-- The standard orthonormal basis of `ℓ²(X)`. -/
def stdBasis (X : Type) : HilbertBasis X ℂ ℓ²(X, ℂ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(X, ℂ))

/-- For a unitary `F : A ⊗ ℂ^c → ℂ^n`, the isometry `ξ ↦ F (a ⊗ ξ)`, tensored with the identity of
the space `ℓ²(Y)`: it maps `|x⟩ ⊗ |y⟩` to `∑ z, F z (a, x) • |z⟩ ⊗ |y⟩`. -/
def blockIsometry {n c Y : Type} [Fintype n] (F : Matrix n (Fin 2 × c) ℂ) (a : Fin 2) :
    ℓ²(c × Y, ℂ) →L[ℂ] ℓ²(n × Y, ℂ) :=
  boundedExtension (stdBasis (c × Y)) fun p => ∑ z, F z (a, p.1) • stdBasis (n × Y) (z, p.2)

variable {ℋ X : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The operator `|i⟩⟨j| ⊗ Tr_A ρ` on `ℋ = A ⊗ C`, where the isometries `J a : C → ℋ` are the maps
`ξ ↦ a ⊗ ξ`, so that `Tr_A ρ = ∑ a, (J a)† ρ (J a)`. -/
def writeUnit (J : Fin 2 → ℓ²(X, ℂ) →L[ℂ] ℋ) (ρ : ℋ →L[ℂ] ℋ) (i j : Fin 2) : ℋ →L[ℂ] ℋ :=
  J i ∘L (∑ a, (J a)† ∘L ρ ∘L J a) ∘L (J j)†

/-- The partial trace `Tr_C T` of an operator `T` on `ℋ = A ⊗ C`, with the matrix elements
`(Tr_C T) a a' = ∑ x, ⟨a ⊗ x, T (a' ⊗ x)⟩`, where `x` runs over the standard basis of `C`. -/
def traceOut (J : Fin 2 → ℓ²(X, ℂ) →L[ℂ] ℋ) (T : ℋ →L[ℂ] ℋ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a a' => ∑' x, ⟪J a (stdBasis X x), T (J a' (stdBasis X x))⟫_ℂ

/-- The channel `τ ↦ Tr_C [U (τ ⊗ Tr_A ρ) U†]`, extended linearly from the matrix units
`τ = |i⟩⟨j|`. -/
def swapEvolveTrace (J : Fin 2 → ℓ²(X, ℂ) →L[ℂ] ℋ) (U ρ : ℋ →L[ℂ] ℋ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun τ := ∑ i, ∑ j, τ i j • traceOut J (U ∘L writeUnit J ρ i j ∘L U†)
  map_add' τ τ' := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z τ := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The storage channel `N_t(τ) = Tr_{GBF} [U_t (τ ⊗ Tr_A ρ) U_t†]` for a bath with harmonic modes,
where `ρ` is the joint Gibbs state of the Hamiltonian at the inverse temperature `β ≤ ∞`. -/
def fieldStorageChannel {K : LocalCleaners} {k : ℕ} {G b ι κ r I : Type} [Fintype G]
    [DecidableEq G] [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] [Fintype r] [DecidableEq r]
    {R d₀ : ℕ} (fac : LogicalFactorization K k G) {c : FieldCoupling k b ι κ r R d₀}
    (e : Eigenbasis c.hamiltonian I) (β : ℝ≥0∞) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  swapEvolveTrace (blockIsometry fac.frame) (e.evolution t) (e.gibbs β)

end Channel

end SharedBath
