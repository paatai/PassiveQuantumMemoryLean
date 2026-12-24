import Proofs.InhomogeneousPeierls.GridSnapPullbackAndImmunity
import Proofs.HierarchicalClusterDecoder.ZeroSpilloverBallParityHelpers
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The memory and its fixed decoder

This file fixes the objects of Section 1 of the note that do not involve the bath:

* the parameters `L = Λ ^ (2k+4)`, `Λ = 5.4·10²⁴`, `N = L³`, `w = (27/16)^k`;
* the spin space of the three-layer welded memory at level `m = 2k+2` on the open cubic lattice
  `{0,…,L-1}³`;
* the commuting checks `Q j = (1 - S j)/2`, the Hamiltonian `H₀ = ∑ j, Q j`, and the
  projections `Psyn s` onto a fixed syndrome;
* the two decoded observables `Zdec`, `Xdec`;
* factorizations of the spin space in which the decoded observables are the Pauli matrices of a
  qubit.

The welded code, its placement on the lattice, the two bare logical chains and the recursive parity
rules are those of Hayden's formalization of the zero-temperature memory. They are used here through
their definitions, not through existential statements.

Everything is written with matrices indexed by spin configurations. `mat` turns an operator on the
many-body Hilbert space into its matrix in the computational basis.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix
open WeldedHierarchy WeldedHierarchy.BDLDecoder

/-! ## Parameters -/

/-- The side `L = Λ ^ (2k+4)` of the open cubic lattice. -/
abbrev sideLength (k : ℕ) : ℕ := bdlBoxSide k

/-- The scale `Λ = 5.4 · 10²⁴`. -/
theorem sideLength_eq (k : ℕ) : sideLength k = 5400000000000000000000000 ^ (2 * k + 4) := rfl

/-- The number of sites `N = L³`. -/
def siteCount (k : ℕ) : ℕ := sideLength k ^ 3

/-- The exponent `w = (27/16)^k`. -/
def w (k : ℕ) : ℝ := (27 / 16 : ℝ) ^ k

/-- A site of the open cubic lattice `{0,…,L-1}³`. -/
abbrev Site (k : ℕ) : Type := Box3D (sideLength k)

/-- The spin configurations at one site: a fixed number of two-valued slots. -/
abbrev Slots : Type := CodeSlotConfig qCodeBDL

/-- A configuration of all spins. The spin Hilbert space is `ℂ^(Spins k)`. -/
abbrev Spins (k : ℕ) : Type := Site k → Slots

/-! ## Checks, Hamiltonian, syndrome projections -/

/-- The matrix, in the computational basis, of an operator on the spin Hilbert space. -/
def mat {k : ℕ}
    (T : ManyBodyHilbertSpace (UniformSite3D (sideLength k) Slots) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D (sideLength k) Slots)) :
    Matrix (Spins k) (Spins k) ℂ :=
  Matrix.toEuclideanCLM (n := Spins k) (𝕜 := ℂ) |>.symm T

/-- The labels of the checks: the `Z` pins of the slots, the `X`-checks, and the `Z`-checks. -/
abbrev Check (k : ℕ) : Type := StaticCSSCheckIdx (sideLength k) qCodeBDL mMaxBDL

/-- The check projection `Q j = (1 - S j)/2`. A label that carries no check (a pin label of a slot
used by the code, or a label beyond the number of checks anchored at its site) gives `0`. -/
def Q (k : ℕ) (j : Check k) : Matrix (Spins k) (Spins k) ℂ :=
  mat (staticCSSCheckProj (bdlLocalDescriptor k) j)

/-- The Hamiltonian of the memory, `H₀ = ∑ j, Q j`. -/
def H0 (k : ℕ) : Matrix (Spins k) (Spins k) ℂ := ∑ j, Q k j

/-- A syndrome records which checks are violated. -/
abbrev Syndrome (k : ℕ) : Type := Check k → Bool

/-- The joint spectral projection of the checks at the syndrome `s`:
the product over all checks of `Q j` when `s j` holds and of `1 - Q j` otherwise. -/
def Psyn (k : ℕ) (s : Syndrome k) : Matrix (Spins k) (Spins k) ℂ :=
  mat ((bdlInhomogeneousSystem k).syndromeProjector s)

/-! ## The decoder -/

/-- Transport of a parity rule for `Z`-check syndromes along an equality of codes. -/
def transportRuleZ {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂)
    (ψ : (B₁.M_Z → ZMod 2) → ZMod 2) : (B₂.M_Z → ZMod 2) → ZMod 2 := h ▸ ψ

/-- Transport of a parity rule for `X`-check syndromes along an equality of codes. -/
def transportRuleX {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂)
    (ψ : (B₁.M_X → ZMod 2) → ZMod 2) : (B₂.M_X → ZMod 2) → ZMod 2 := h ▸ ψ

/-- The recursive parity rule `ψ_m` for the syndrome of the `Z`-checks, `m = 2k+2`. -/
def psiZ (k : ℕ) : (BDLWeldedCheckZ k → ZMod 2) → ZMod 2 :=
  transportRuleZ (bdlIteratedBundled_eq (k + 1)) (multiscaleParityRuleDual k)

/-- The recursive parity rule `ψ_m^∨` for the syndrome of the `X`-checks, `m = 2k+2`. -/
def psiX (k : ℕ) : (BDLWeldedCheckX k → ZMod 2) → ZMod 2 :=
  transportRuleX (bdlIteratedBundled_eq (k + 1)) (multiscaleParityRulePrimal k)

/-- The bare logical operator `Z̄`: the Pauli `Z` on the bare logical chain of the welded code. -/
def Zbar (k : ℕ) : Matrix (Spins k) (Spins k) ℂ := mat (weylPauliZ (bdlPushChain k (bdlWeldedLZ k)))

/-- The bare logical operator `X̄`: the Pauli `X` on the bare logical chain of the welded code. -/
def Xbar (k : ℕ) : Matrix (Spins k) (Spins k) ℂ := mat (weylPauliX (bdlPushChain k (bdlWeldedLX k)))

/-- `Z_dec = Z̄ ∑ s, (-1)^{ψ_m(s_Z)} P_s`. Here `s_Z = bdlPullSynZ k s` is the part of the syndrome
on the `Z`-checks, without the pins, and `signScalar a = (-1)^a`. -/
def Zdec (k : ℕ) : Matrix (Spins k) (Spins k) ℂ :=
  Zbar k * ∑ s : Syndrome k, signScalar (psiZ k (bdlPullSynZ k s)) • Psyn k s

/-- `X_dec = X̄ ∑ s, (-1)^{ψ_m^∨(s_X)} P_s`. Here `s_X = bdlPullSynX k s` is the part of the syndrome
on the `X`-checks. -/
def Xdec (k : ℕ) : Matrix (Spins k) (Spins k) ℂ :=
  Xbar k * ∑ s : Syndrome k, signScalar (psiX k (bdlPullSynX k s)) • Psyn k s

/-! ## The encoded qubit -/

/-- The Pauli matrix `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

seal bdlBoxSide in
/-- A factorization `H_spin = A ⊗ G`, `A = ℂ²`, of the spin space in which the decoded observables
are the standard Pauli matrices on `A`. The columns of `W` are the vectors `a ⊗ g`.

It depends on the memory only, so it is fixed before any perturbation is chosen. That the checks act
on `G` is a consequence, see `LogicalFactorization.exists_check`. Such factorizations exist, see
`exists_logicalFactorization`. -/
structure LogicalFactorization (k : ℕ) (G : Type) [Fintype G] [DecidableEq G] where
  /-- The unitary `A ⊗ G → H_spin`. -/
  W : Matrix (Spins k) (Fin 2 × G) ℂ
  isometry : Wᴴ * W = 1
  coisometry : W * Wᴴ = 1
  /-- `Z_dec` acts as the Pauli matrix `Z` on `A`. -/
  Zdec_eq : Wᴴ * Zdec k * W = pauliZ ⊗ₖ (1 : Matrix G G ℂ)
  /-- `X_dec` acts as the Pauli matrix `X` on `A`. -/
  Xdec_eq : Wᴴ * Xdec k * W = pauliX ⊗ₖ (1 : Matrix G G ℂ)

end SharedBath
