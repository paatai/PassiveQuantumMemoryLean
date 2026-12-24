/-
Copyright 2026 The Passive Quantum Memory Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in
compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.

The definitions from `cleanCylinderX` on are adapted from `passive-quantum-memory`, files
`TwoStageCleanerComposition.lean`, `WitnessLiftingAndParityImmunity.lean` and
`ZeroSpilloverBallParityHelpers.lean` in `Proofs/HierarchicalClusterDecoder`. Changes: the local
cleaners are a parameter, and the comments are new.
-/
import Proofs.HierarchicalClusterDecoder.ZeroSpilloverBallParityHelpers

/-!
# The parity functions of the decoder

This file defines the two recursive parity functions of the decoder, Definition 5.2 of Hayden's
paper [H].

In a step `R_X^{(3)}` the decoder replaces the syndrome by a coarser one. Before that it cleans the
syndrome: on each cylinder, and then on each star, it adds a chain, the *local cleaner*, that
removes the violated checks there and moves few of them to the neighbours. The parity functions
depend on the choice of these chains. Lemmas 4.1 and 4.2 of [H] choose them by an explicit rule;
this rule is `haydenCleaners` in `SharedBath/HaydenCleaners.lean`, and the main theorems are about
it.

The proof uses only properties of the cleaners that Lemmas 4.1 and 4.2 of [H] state. So here the
cleaners are a parameter: `StepCleaners` lists the properties, and `LocalCleaners` is a choice of
cleaners for all steps. Hayden's formalization takes some cleaners with these properties by the
axiom of choice. Except for the parameter, the definitions below are the ones of his formalization,
and they have the same names.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Classical

/-- Local cleaners for the step `R_X^{(3)}` from the code `pcode`, with `M + 1` shells.

A syndrome `r` that is restricted to one cylinder or one star is a local syndrome. The predicates
`IsValidCylinderCleaner` and `IsValidStarCleaner` contain the support, the syndrome and the export
bound of Lemmas 4.1 and 4.2(i) of [H]:

* `IsValidCylinderCleaner pcode M r x u`: the chain `u` lives on the cylinder `x`, its syndrome
  there is `r`, and it moves at most `4/3 · |r|` violated checks to the stars, counted as in [H];
* `IsValidStarCleaner pcode M r q v`: the chain `v` lives on the star `q`, its syndrome there is
  `r`, and it moves at most `4/3 · ‖r‖` violated checks to the coarse checks, where `‖r‖` is the
  collapsed weight of [H], Section 4.1. -/
structure StepCleaners {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
    [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X] (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) where
  /-- The cleaner of the cylinder `x` for the local syndrome `r`. -/
  cylinder : (BDLStepXMZ pcode M → ZMod 2) → M_X → BDLStepXQ pcode M → ZMod 2
  /-- The zero syndrome is not changed. -/
  cylinder_zero : ∀ x, cylinder 0 x = 0
  /-- The cleaner of `x` lives on `x`. -/
  cylinder_support : ∀ r x e, cylinder r x e ≠ 0 → ∃ e', e = Sum.inl e' ∧ cX1OwnerX pcode M e' = x
  /-- If an `X`-check and a `Z`-check of `pcode` have at most two qubits in common, then the cleaner
  is valid for each local syndrome that has a valid cleaner. -/
  cylinder_valid :
    (∀ x z, (Finset.univ.filter fun q => pcode.checkX x q ≠ 0 ∧ pcode.checkZ z q ≠ 0).card ≤ 2) →
    ∀ r x, (∃ u, IsValidCylinderCleaner pcode M r x u) →
      IsValidCylinderCleaner pcode M r x (cylinder r x)
  /-- The cleaner of the star `q` for the local syndrome `r`. -/
  star : (BDLStepXMZ pcode M → ZMod 2) → Q → BDLStepXQ pcode M → ZMod 2
  /-- The zero syndrome is not changed. -/
  star_zero : ∀ q, star 0 q = 0
  /-- The cleaner of `q` lives on `q`. -/
  star_support : ∀ r q e, star r q e ≠ 0 → ∃ e', e = Sum.inr e' ∧ cQ1OwnerQ pcode M e' = q
  /-- The cleaner is valid for each local syndrome that has a valid cleaner. -/
  star_valid : ∀ r q, (∃ v, IsValidStarCleaner pcode M r q v) →
    IsValidStarCleaner pcode M r q (star r q)

/-- A choice of local cleaners for each step `R_X^{(3)}`. -/
class LocalCleaners where
  /-- The cleaners of the step from the code `pcode`. -/
  step : ∀ {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z] [DecidableEq M_Z]
    [Fintype M_X] [DecidableEq M_X] (pcode : CSSCode3D Q M_Z M_X) (M : ℕ), StepCleaners pcode M

variable [LocalCleaners] {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
  [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X]

/-! ## The two-stage cleaner -/

/-- The cleaner of the cylinder `x` for the syndrome `S`. It depends on the restriction of `S` to
`x`. -/
def cleanCylinderX (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S : BDLStepXMZ pcode M → ZMod 2)
    (x : M_X) : BDLStepXQ pcode M → ZMod 2 :=
  (LocalCleaners.step pcode M).cylinder (restrictCX2 pcode M x S) x

/-- The first stage: clean all cylinders. -/
def cleanStage1X (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S : BDLStepXMZ pcode M → ZMod 2) :
    BDLStepXQ pcode M → ZMod 2 :=
  ∑ x : M_X, cleanCylinderX pcode M S x

/-- The cleaner of the star `q0` for the syndrome `S1` that the first stage leaves. It depends on
the restriction of `S1` to `q0`. -/
def cleanStarQ (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S1 : BDLStepXMZ pcode M → ZMod 2) (q0 : Q) :
    BDLStepXQ pcode M → ZMod 2 :=
  (LocalCleaners.step pcode M).star (restrictCQ2 pcode M q0 S1) q0

/-- The second stage: clean all stars. -/
def cleanStage2Q (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S1 : BDLStepXMZ pcode M → ZMod 2) :
    BDLStepXQ pcode M → ZMod 2 :=
  ∑ q0 : Q, cleanStarQ pcode M S1 q0

/-- The chain `c_clean(S)` of [H], Lemma 4.2(ii): first clean all cylinders, then all stars. -/
def cleanTwoStageRX (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S : BDLStepXMZ pcode M → ZMod 2) :
    BDLStepXQ pcode M → ZMod 2 :=
  let fX := cleanStage1X pcode M S
  let S1 := S + syndrome (dualCode (bdlCylinderStepX pcode M)) fX
  fX + cleanStage2Q pcode M S1

/-- The coarse chain that the cleaned chain `h + c_clean(∂h)` projects to. -/
def rxCleanedCoarseProj (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (h : BDLStepXQ pcode M → ZMod 2) :
    Q → ZMod 2 :=
  projCylinderLXLayer pcode M 0
    (h + cleanTwoStageRX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))

/-- The coarse syndrome of a cleaned step: the values of the cleaned syndrome on the coarse checks
of layer `0`. If `S` is the syndrome of a chain, then the three layers have the same values, by [H],
Lemma 4.2(ii). -/
def rxCleanedCoarseSyndrome (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S : BDLStepXMZ pcode M → ZMod 2) : M_Z → ZMod 2 :=
  let S2 := S + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanTwoStageRX pcode M S)
  fun z0 => S2 (Sum.inr (Sum.inr (z0, 0)))

/-! ## The recursive parity functions -/

/-- The parity function after a cleaned step: the parity function `ψ_0` at the coarse syndrome, plus
the pairing of the logical chain with `c_clean(S)`. -/
def rxCleanedParityRule (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (ψ_0 : (M_Z → ZMod 2) → ZMod 2)
    (L_Z : Q → ZMod 2) (S : BDLStepXMZ pcode M → ZMod 2) : ZMod 2 :=
  ψ_0 (rxCleanedCoarseSyndrome pcode M S) +
    dualPairing (liftCylinderLZ pcode M L_Z) (cleanTwoStageRX pcode M S)

/-- The parity function `ψ_m^∨` of [H], Definition 5.2, at level `m = 2k+2`: a function of the
syndrome of the `X`-checks. It is zero at level `2`. Two levels up it is a parity step followed by a
cleaned step. -/
def multiscaleParityRulePrimal : (k : ℕ) → ((bdlIteratedBundled (k + 1)).M_X → ZMod 2) → ZMod 2
  | 0 => fun _ => 0
  | k + 1 =>
      let B := bdlIteratedBundled (k + 1)
      let B1 := bdlRandomStepX B
      let ψ1 := rzCoarseParityRule (bdlPerturbedOfBundled B) bdlSubdivPred
        (multiscaleParityRulePrimal k)
      rxCleanedParityRule (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred
        ψ1 (stepXLX B (bdlIteratedLX (k + 1)))

/-- The parity function `ψ_m` of [H], Definition 5.2, at level `m = 2k+2`: a function of the
syndrome of the `Z`-checks. It is zero at level `2`. Two levels up it is a cleaned step followed by
a parity step. -/
def multiscaleParityRuleDual : (k : ℕ) → ((bdlIteratedBundled (k + 1)).M_Z → ZMod 2) → ZMod 2
  | 0 => fun _ => 0
  | k + 1 =>
      let B := bdlIteratedBundled (k + 1)
      let B1 := bdlRandomStepX B
      let ψ1 := rxCleanedParityRule (bdlPerturbedOfBundled B) bdlSubdivPred
        (multiscaleParityRuleDual k) (bdlIteratedLZ (k + 1))
      rzCoarseParityRule (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred ψ1

end SharedBath
