import SharedBath.Memory
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The shared bath, the perturbed Hamiltonian, and its Gibbs state

The bath `B` is an arbitrary nonzero finite-dimensional Hilbert space `ℂ^b`. The total space is
`ℂ^(Spins k × b)`, and the operator norm of a matrix is the norm of the operator it defines on this
Hilbert space (`Matrix.Norms.L2Operator`).
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal Matrix.Norms.L2Operator

/-! ## Couplings -/

/-- `V` is supported on the spins at the sites in `A` and on an arbitrary part of the bath: it has
the form `V₀ ⊗ 1`, where `V₀` acts on the spins in `A` and the bath, and `1` is the identity on all
other spins. -/
def SupportedOn {k : ℕ} {b : Type} (A : Finset (Site k))
    (V : Matrix (Spins k × b) (Spins k × b) ℂ) : Prop :=
  ∃ V₀ : Matrix ((A → Slots) × b) ((A → Slots) × b) ℂ, ∀ (s s' : Spins k) (β β' : b),
    V (s, β) (s', β') =
      if ∀ x, x ∉ A → s x = s' x then V₀ (fun x => s x, β) (fun x => s' x, β') else 0

seal bdlBoxSide in
/-- A bath Hamiltonian together with local perturbations `V i`. Each `V i` is self-adjoint and is
supported on the spins of a cube of side at most `R` and on an arbitrary part of the bath. A site
lies in at most `d₀` of the assigned cubes, counting repeated cubes with multiplicity. -/
structure Coupling (k : ℕ) (b ι : Type) [Fintype b] [DecidableEq b] [Fintype ι] (R d₀ : ℕ) where
  /-- The bath Hamiltonian, which is arbitrary. -/
  HB : Matrix b b ℂ
  HB_hermitian : HB.IsHermitian
  /-- The local perturbations. -/
  V : ι → Matrix (Spins k × b) (Spins k × b) ℂ
  V_hermitian : ∀ i, (V i).IsHermitian
  /-- The smallest corner of the cube assigned to `V i`, a site of the lattice. -/
  corner : ι → Site k
  /-- The side of the cube assigned to `V i`, counted in sites. The cube is cut off at the boundary
  of the lattice. -/
  side : ι → ℕ
  one_le_side : ∀ i, 1 ≤ side i
  side_le : ∀ i, side i ≤ R
  supported : ∀ i, SupportedOn (boxCube (corner i) (side i)) (V i)
  multiplicity : ∀ x : Site k,
    (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀

/-- The total Hamiltonian `H = H₀ + H_B + ∑ i, V i`. -/
def Coupling.hamiltonian {k : ℕ} {b ι : Type} [Fintype b] [DecidableEq b] [Fintype ι] {R d₀ : ℕ}
    (c : Coupling k b ι R d₀) : Matrix (Spins k × b) (Spins k × b) ℂ :=
  H0 k ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix (Spins k) (Spins k) ℂ) ⊗ₖ c.HB + ∑ i, c.V i

/-! ## Gibbs states and time evolution -/

section Gibbs

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The lowest eigenvalue of a self-adjoint matrix. -/
def groundEnergy (H : Matrix n n ℂ) : ℝ := sInf (spectrum ℝ H)

/-- The orthogonal projection onto the lowest eigenspace of a self-adjoint matrix. -/
def groundProjection (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
    (Module.End.eigenspace (Matrix.toEuclideanLin H) (groundEnergy H : ℂ)).starProjection

/-- The Gibbs weight: `e^{-βH}` for `β < ∞`, and the projection onto the lowest eigenspace for
`β = ∞`. -/
def gibbsWeight (H : Matrix n n ℂ) (β : ℝ≥0∞) : Matrix n n ℂ :=
  if β = ∞ then groundProjection H else NormedSpace.exp (-(β.toReal : ℂ) • H)

/-- The joint Gibbs state `ρ = e^{-βH} / Tr e^{-βH}`. At `β = ∞` this is the normalized projection
onto the lowest eigenspace. -/
def gibbs (H : Matrix n n ℂ) (β : ℝ≥0∞) : Matrix n n ℂ :=
  (gibbsWeight H β).trace⁻¹ • gibbsWeight H β

/-- The time evolution `U_t = e^{-itH}`. -/
def evolution (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)

end Gibbs

end SharedBath
