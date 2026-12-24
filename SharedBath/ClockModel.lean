import SharedBath.Bath
import SharedBath.Labels
import Mathlib.Data.ZMod.ValMinAbs

/-!
# A bath that erases the memory

This file defines the baths and the couplings in the proof of Theorem 4. The bath has the basis
`|b, x, E⟩`. The branch `b` selects one of the four logical operators `1, X̄, Z̄, X̄ Z̄`. The clock
`x` counts the steps in which this operator is applied to the memory, one qubit at a time. The
register `E` keeps the energy balance. The clock runs through four intervals:

* an idle interval of `idle` steps;
* `ramp` steps, in which the register collects energy from the coupling to pinned spins;
* one work step for each qubit of the code, in which the branch operator is applied to this qubit
  and the change of the energy of the memory is taken from the register;
* a second idle interval of `idle` steps.

The unit of the register is `1/κ`, which is also the strength of the terms. Every step also acts
with a traceless Pauli operator on the spins. If the branch operator is trivial, then this is the
Pauli matrix `Z` on a pinned spin of a site that carries no qubit of the code, and each step uses
its own site.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder

seal bdlBoxSide in
/-- The part of a Pauli operator that acts on the slot `p`. -/
def slotPart {k : ℕ} (g : PauliChain k) (p : BoxSlot3D (sideLength k) qCodeBDL) : PauliChain k :=
  (fun p' => if p' = p then g.1 p else 0, fun p' => if p' = p then g.2 p else 0)

/-- The chains of the Pauli matrix `Z` on the slot `i` of the site `v`. -/
def pinChain {k : ℕ} (v : Site k) (i : Fin qCodeBDL) : PauliChain k := (singleSlotChain v i, 0)

/-- The slots of a free site that are used by the bath. -/
def markSlot : Fin qCodeBDL := ⟨0, q_code_bdl_pos⟩

/-- The slots of a free site whose spin supplies the energy in a ramp step. -/
def rampSlot : Fin qCodeBDL := ⟨1, by norm_num [qCodeBDL]⟩

/-- The number of qubits of the welded code. -/
def qubitCount (k : ℕ) : ℕ := Fintype.card (BDLWeldedQubit k)

/-- The slot of the `j`-th qubit of the code. -/
def qubitSlot (k : ℕ) (j : Fin (qubitCount k)) : BoxSlot3D (sideLength k) qCodeBDL :=
  bdlQubitSiteSlot k ((Fintype.equivFin (BDLWeldedQubit k)).symm j)

/-- The chains of the branch operator `X̄ ^ b.1 * Z̄ ^ b.2`. -/
def branchChain (k : ℕ) (b : Bool × Bool) : PauliChain k :=
  (if b.2 then (logicalZ k).1 else 0, if b.1 then (logicalX k).2 else 0)

/-- The logical operator applied in the branch `b`. -/
def branchOp (k : ℕ) (b : Bool × Bool) : Matrix (Spins k) (Spins k) ℂ :=
  (if b.1 then Xbar k else 1) * (if b.2 then Zbar k else 1)

/-- The parameters of the bath, and the sites of the steps. -/
structure ClockData (k : ℕ) where
  /-- The inverse of the coupling strength. -/
  κ : ℕ
  κ_pos : 0 < κ
  /-- The number of steps in each idle interval. -/
  idle : ℕ
  /-- The number of ramp steps. -/
  ramp : ℕ
  /-- A bound for the number of checks flipped by a Pauli operator on one slot. -/
  h : ℕ
  h_pos : 0 < h
  card_flipSet_le : ∀ (g : PauliChain k) (p : BoxSlot3D (sideLength k) qCodeBDL),
    (flipSet k (slotPart g p)).card ≤ h
  /-- The site of a step. It carries no qubit of the code. -/
  site : Fin (idle + ramp + qubitCount k + idle) → Site k
  site_injective : Function.Injective site
  site_free : ∀ x q, site x ≠ bdlGridVertexQ k q

namespace ClockData

variable {k : ℕ} (Y : ClockData k)

/-- The number of steps. -/
abbrev len : ℕ := Y.idle + Y.ramp + qubitCount k + Y.idle

/-- The largest absolute value of the register. -/
def bound : ℕ := Y.ramp + Y.κ * Y.h * qubitCount k

/-- The basis of the bath: the branch, the clock and the register. -/
abbrev Bath : Type := (Bool × Bool) × Fin (Y.len + 1) × ZMod (2 * Y.bound + 1)

/-- The register values, in units of `1/κ`, that are used at the clock position `x`. -/
def Allowed (x : ℕ) (e : ℤ) : Prop :=
  if x ≤ Y.idle then e = 0
  else if x ≤ Y.idle + Y.ramp then ((x - Y.idle : ℤ) - 2 * Y.κ ≤ 2 * e ∧ e ≤ x - Y.idle)
  else ((Y.ramp : ℤ) - 2 * Y.κ - 2 * (Y.κ * Y.h * qubitCount k) ≤ 2 * e ∧
    e ≤ Y.ramp + Y.κ * Y.h * qubitCount k)

open Classical in
/-- The energy of a basis vector of the bath: the register value where it is allowed, and a large
penalty elsewhere. -/
def energy (y : Y.Bath) : ℝ :=
  if Y.Allowed y.2.1 y.2.2.valMinAbs then (y.2.2.valMinAbs : ℝ) / Y.κ else Fintype.card Y.Bath

/-- The Hamiltonian of the bath. -/
def HB : Matrix Y.Bath Y.Bath ℂ := Matrix.diagonal fun y => (Y.energy y : ℂ)

/-- The position of a work step among the qubits of the code. -/
def workIndex (x : Fin Y.len)
    (hx : Y.idle + Y.ramp ≤ x.val ∧ x.val < Y.idle + Y.ramp + qubitCount k) :
    Fin (qubitCount k) := ⟨x.val - (Y.idle + Y.ramp), by omega⟩

open Classical in
/-- The Pauli operator applied in the step `x` of the branch `b`. In a work step it is the part of
the branch operator on the corresponding qubit. If this is trivial, and in all other steps, it is
the Pauli matrix `Z` on the first slot of the free site of the step. -/
def stepChain (x : Fin Y.len) (b : Bool × Bool) : PauliChain k :=
  if hx : Y.idle + Y.ramp ≤ x.val ∧ x.val < Y.idle + Y.ramp + qubitCount k then
    if slotPart (branchChain k b) (qubitSlot k (Y.workIndex x hx)) = 0 then
      pinChain (Y.site x) markSlot
    else slotPart (branchChain k b) (qubitSlot k (Y.workIndex x hx))
  else pinChain (Y.site x) markSlot

/-- The eigenvalue `±1` of the spin that supplies the energy in the ramp step `x`, for the syndrome
`s`. -/
def pinValue (x : Fin Y.len) (s : Finset (Check k)) : ℤ :=
  if Sum.inl (Y.site x, rampSlot) ∈ s then -1 else 1

/-- The change of the register in the step `x`, if the memory has the syndrome `s`: the pin value in
a ramp step, minus `κ` times the change of the energy of the memory. -/
def stepShift (x : Fin Y.len) (b : Bool × Bool) (s : Finset (Check k)) : ℤ :=
  (if Y.idle ≤ x.val ∧ x.val < Y.idle + Y.ramp then Y.pinValue x s else 0) -
    Y.κ * (((s ∆ flipSet k (Y.stepChain x b)).card : ℤ) - s.card)

/-- The operator `|E⟩ ↦ |E + a⟩` on the register. -/
def shiftMatrix (m : ℕ) (a : ℤ) : Matrix (ZMod m) (ZMod m) ℂ :=
  fun E E' => if E = E' + (a : ZMod m) then 1 else 0

/-- The operator of the step `x` of the branch `b` on the spins and the register. -/
def stepOp (x : Fin Y.len) (b : Bool × Bool) :
    Matrix (Spins k × ZMod (2 * Y.bound + 1)) (Spins k × ZMod (2 * Y.bound + 1)) ℂ :=
  ∑ s : Finset (Check k), (pauli (Y.stepChain x b) * Psyn k (boolSyndrome s)) ⊗ₖ
    shiftMatrix (2 * Y.bound + 1) (Y.stepShift x b s)

/-- The step `x` of the branch `b`, together with the move of the clock from `x` to `x + 1`. -/
def hop (x : Fin Y.len) (b : Bool × Bool) : Matrix (Spins k × Y.Bath) (Spins k × Y.Bath) ℂ :=
  fun p q => if p.2.1 = b ∧ q.2.1 = b ∧ p.2.2.1 = x.succ ∧ q.2.2.1 = x.castSucc then
    Y.stepOp x b (p.1, p.2.2.2) (q.1, q.2.2.2) else 0

/-- The hopping amplitude between the clock positions `x` and `x + 1`. -/
def amplitude (x : Fin Y.len) : ℝ :=
  Real.sqrt ((x.val + 1) * (Y.len - x.val)) / (Y.κ * Y.len)

/-- The coupling to the spin that supplies the energy in the ramp step `p`. It is switched on at the
clock positions behind this step. -/
def rampTerm (p : Fin Y.ramp) : Matrix (Spins k × Y.Bath) (Spins k × Y.Bath) ℂ :=
  (-(1 / Y.κ : ℝ) : ℂ) •
    (pauli (pinChain (Y.site ⟨Y.idle + p.val, by have := p.isLt; omega⟩) rampSlot) ⊗ₖ
      Matrix.diagonal fun y : Y.Bath => if Y.idle + p.val < y.2.1.val then 1 else 0)

/-- The labels of the terms: the steps of the branches, and the ramp terms. -/
abbrev Label : Type := (Fin Y.len × (Bool × Bool)) ⊕ Fin Y.ramp

/-- The terms of the coupling. -/
def V : Y.Label → Matrix (Spins k × Y.Bath) (Spins k × Y.Bath) ℂ :=
  Sum.elim (fun a => (Y.amplitude a.1 : ℂ) • (Y.hop a.1 a.2 + (Y.hop a.1 a.2)ᴴ)) Y.rampTerm

/-- The total Hamiltonian. -/
def hamiltonian : Matrix (Spins k × Y.Bath) (Spins k × Y.Bath) ℂ :=
  H0 k ⊗ₖ (1 : Matrix Y.Bath Y.Bath ℂ) + (1 : Matrix (Spins k) (Spins k) ℂ) ⊗ₖ Y.HB + ∑ a, Y.V a

/-- The time at which the clock position `x` has moved to `len - x`. -/
def time : ℝ := Real.pi * Y.len * Y.κ / 2

/-- The initial states of the bath that take part in the transfer: the branch is arbitrary, the
clock is in the first idle interval, and the register is zero. -/
def initial (p : (Bool × Bool) × Fin (Y.idle + 1)) : Y.Bath :=
  (p.1, ⟨p.2.val, by have := p.2.isLt; simp only [len]; omega⟩, 0)

/-- A syndrome is typical if the pins supply enough energy in the ramp steps: after `j` of them the
register has at least the value `j / 2 - κ`. -/
def Typical (s : Finset (Check k)) : Prop :=
  ∀ j ≤ Y.ramp, (j : ℤ) - 2 * Y.κ ≤
    2 * ∑ x : Fin Y.len with Y.idle ≤ x.val ∧ x.val < Y.idle + j, Y.pinValue x s

end ClockData

end SharedBath
