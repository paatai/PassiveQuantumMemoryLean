import SharedBath.Memory
import SharedBath.Syndrome

/-!
# Pauli chains on the lattice and local label families

A Pauli operator `Z(a) X(b)` on the spins is recorded by the pair `(a, b)` of its chains. This file
defines the set of checks it flips, the commutation sign of two Pauli operators, and families of
Pauli operators of bounded support, together with the resulting `SyndromeData`.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder

/-- An `𝔽₂`-chain on the spin slots of the lattice. -/
abbrev Chain (k : ℕ) : Type := BoxSlot3D (sideLength k) qCodeBDL → ZMod 2

/-- The chains `(a, b)` of a Pauli operator `Z(a) X(b)`. -/
abbrev PauliChain (k : ℕ) : Type := Chain k × Chain k

/-- The site at which a check is anchored. -/
def checkSite {k : ℕ} : Check k → Site k
  | Sum.inl (v, _) => v
  | Sum.inr (Sum.inl (v, _)) => v
  | Sum.inr (Sum.inr (v, _)) => v

/-- The checks that anticommute with `Z(a) X(b)`. -/
def flipSet (k : ℕ) (g : PauliChain k) : Finset (Check k) :=
  Finset.univ.filter fun j => staticCSSPauliFlip (bdlLocalDescriptor k) g.1 g.2 j = true

/-- The commutation sign of two Pauli operators. -/
def pauliSign {k : ℕ} (g h : PauliChain k) : ℝ :=
  if ∑ p, g.1 p * h.2 p + ∑ p, g.2 p * h.1 p = 0 then 1 else -1

/-- A finite family of Pauli operators on the lattice of side `L` with `q` slots per site such that
the operator `ℓ` is supported in the cube of side `R` with smallest corner `corner ℓ`, and at most
`D` of them have the same corner. -/
structure LabelFamily (L q : ℕ) (Λ : Type) [Fintype Λ] (R D : ℕ) where
  corner : Λ → Box3D L
  chain : Λ → (BoxSlot3D L q → ZMod 2) × (BoxSlot3D L q → ZMod 2)
  supported : ∀ ℓ p, (chain ℓ).1 p ≠ 0 ∨ (chain ℓ).2 p ≠ 0 → p.1 ∈ boxCube (corner ℓ) R
  multiplicity : ∀ x : Box3D L, (Finset.univ.filter fun ℓ => corner ℓ = x).card ≤ D

/-- The flip sets and signs of a label family, relative to all Pauli operators. -/
def LabelFamily.data {k : ℕ} {Λ : Type} [Fintype Λ] {R D : ℕ}
    (L : LabelFamily (sideLength k) qCodeBDL Λ R D) :
    SyndromeData (Check k) Λ (PauliChain k) where
  mask ℓ := flipSet k (L.chain ℓ)
  syn g := flipSet k g
  sgn g ℓ := pauliSign (L.chain ℓ) g

/-- A set of violated checks, as a function to `Bool`. -/
def boolSyndrome {k : ℕ} (s : Finset (Check k)) : Syndrome k := fun j => decide (j ∈ s)

/-- The sign of the decoder in the `X`-check sector. -/
def signX [K : LocalCleaners] (k : ℕ) (s : Finset (Check k)) : ℝ :=
  if psiX K k (bdlPullSynX k (boolSyndrome s)) = 0 then 1 else -1

/-- The sign of the decoder in the `Z`-check sector. -/
def signZ [K : LocalCleaners] (k : ℕ) (s : Finset (Check k)) : ℝ :=
  if psiZ K k (bdlPullSynZ k (boolSyndrome s)) = 0 then 1 else -1

/-- The matrix of the Pauli operator with chains `g`: first `Z(a)`, then `X(b)`. -/
def pauli {k : ℕ} (g : PauliChain k) : Matrix (Spins k) (Spins k) ℂ :=
  mat (weylPauliX g.2) * mat (weylPauliZ g.1)

/-- The chains of the bare logical operator `X̄`. -/
def logicalX (k : ℕ) : PauliChain k := (0, bdlPushChain k (bdlWeldedLX k))

/-- The chains of the bare logical operator `Z̄`. -/
def logicalZ (k : ℕ) : PauliChain k := (bdlPushChain k (bdlWeldedLZ k), 0)

end SharedBath
