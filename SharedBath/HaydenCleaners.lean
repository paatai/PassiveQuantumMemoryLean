/-
Copyright 2026 The Passive Quantum Memory Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in
compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.

The proof of `sum_weightNetExportXQ_le` is adapted from `exists_local_cylinder_cleaner` in
`passive-quantum-memory`, file `Proofs/HierarchicalClusterDecoder/Stage1CylinderCleaner.lean`.
Changes: only the estimate for the sum over the three candidates is kept, as a lemma of its own.
-/
import SharedBath.Decoder

/-!
# The local cleaners of Hayden's decoder

This file defines the local cleaners by the explicit rule of Lemmas 4.1 and 4.2 of Hayden's paper
[H], and proves that they are valid. The main theorems are about the decoder with these cleaners.

*Cylinders, Lemma 4.1.* Let `r` be the local syndrome of a chain on the cylinder `x`. The baseline
chain is the chain on `x` with syndrome `r` that vanishes on the radial cells, on the canonical
corner segments, and on the vertical cells over one base point of the rim. Three gauge changes on
the rim, one for each reference layer `b₀`, give three chains with the same syndrome and with no
vertical cells. The cleaner is the one with the smallest net export to the stars: one for each arm,
in each layer, on which it violates an odd number of checks. In a tie the smallest `b₀` wins.

*Stars, Lemma 4.2.* Let `r` be the local syndrome of a chain on the star `q`. There are two chains
on `q` with syndrome `r`: one vanishes on the hub of layer `0`, and the other one is its complement.
The cleaner is the one that moves fewer violated checks to the coarse checks. In a tie the first one
wins.

If `r` is not the local syndrome of a chain, then the cleaner is zero, as in Section 3 of the note.

The chains in the code complex are functions on `BDLStepXQ pcode M`, and the cells are

* `Sum.inl (Sum.inl (v, b))`: the radial cell at the vertex `v` of a cylinder, in layer `b`;
* `Sum.inl (Sum.inr (Sum.inl (s, b)))`: the azimuthal segment `s` of a cylinder, in layer `b`;
* `Sum.inl (Sum.inr (Sum.inr (v, w)))`: the vertical cell over the rim vertex `v` of a cylinder,
  from layer `0` to layer `w + 1`;
* `Sum.inr (u, b)`: the vertex `u` of a star, in layer `b`. The hub of the star `q` is `Sum.inl q`.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Classical

variable {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z] [DecidableEq M_Z]
  [Fintype M_X] [DecidableEq M_X] (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)

/-! ## The rule for the cylinders -/

/-- `e` is the baseline chain on the cylinder `x` for the local syndrome `r`. -/
structure IsCylinderBase (r : BDLStepXMZ pcode M → ZMod 2) (x : M_X)
    (e : BDLStepXQ pcode M → ZMod 2) : Prop where
  /-- The chain lives on the cylinder `x`. -/
  support : ∀ i, e i ≠ 0 → ∃ i', i = Sum.inl i' ∧ cX1OwnerX pcode M i' = x
  /-- Its syndrome on `x` is `r`. -/
  syndrome_eq : restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) e) = r
  /-- It vanishes on all radial cells. -/
  radial : ∀ v b, e (Sum.inl (Sum.inl (v, b))) = 0
  /-- It vanishes on the canonical corner segment of each `Z`-check `z` that meets `x`. -/
  corner : ∀ (z : M_Z) (h : ∃ q, pcode.checkX x q ≠ 0 ∧ pcode.checkZ z q ≠ 0) (b : Fin 3),
    e (Sum.inl (Sum.inr (Sum.inl (cornerSeg pcode M x (WeldedHierarchy.canonicalSquareQ pcode x z h)
      z (WeldedHierarchy.canonicalSquareQ_spec pcode x z h).1
      (WeldedHierarchy.canonicalSquareQ_spec pcode x z h).2, b)))) = 0
  /-- It vanishes on the two vertical cells over one base point of the rim. The base point is the
  rim vertex of some qubit of `x`. -/
  vertical : ∀ (h : ∃ q, pcode.checkX x q ≠ 0) (w : Fin 2),
    e (Sum.inl (Sum.inr (Sum.inr (⟨(x, Sum.inl h.choose), h.choose_spec⟩, w)))) = 0

/-- The gauge change `φ^{(b₀)}` of [H], proof of Lemma 4.1. It lives on the rim. Let `u₀ = 0`, and
let `u₁` and `u₂` be the values of `e` on the two vertical cells over a rim vertex. Then the value
of `φ^{(b₀)}` at this vertex in layer `b` is `u_{b₀} + u_b`. -/
def rimCochain (b₀ : Fin 3) (e : BDLStepXQ pcode M → ZMod 2) : BDLStepXMX pcode M → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr (v, b) =>
      let u : Fin 3 → ZMod 2 := ![0, e (Sum.inl (Sum.inr (Sum.inr (v.val.1, 0)))),
        e (Sum.inl (Sum.inr (Sum.inr (v.val.1, 1))))]
      if v.val.2 = Fin.last M then u b₀ + u b else 0

/-- The candidate `c_x^{(b₀)} = e + δ⁰ φ^{(b₀)}` on the cylinder `x`, for a baseline chain `e`. -/
def cylinderCandidate (x : M_X) (e : BDLStepXQ pcode M → ZMod 2) (b₀ : Fin 3) :
    BDLStepXQ pcode M → ZMod 2 :=
  restrictCX1 pcode M x
    (e + checkGen (dualCode (bdlCylinderStepX pcode M)) (rimCochain pcode M b₀ e))

/-- The smallest index at which `W` is minimal. -/
def firstMin (W : Fin 3 → ℕ) : Fin 3 :=
  if W 0 ≤ W 1 ∧ W 0 ≤ W 2 then 0 else if W 1 ≤ W 2 then 1 else 2

/-- The cleaner of the cylinder `x` for the local syndrome `r`, by [H], Lemma 4.1. The number
`weightNetExportXQ pcode M c` is the net export of `c` to the stars, that is, the collapsed weight
of [H], Section 4.1. The checks along one arm in one layer count as their parity. -/
def cylinderRule (r : BDLStepXMZ pcode M → ZMod 2) (x : M_X) : BDLStepXQ pcode M → ZMod 2 :=
  if r = 0 then 0
  else if h : ∃ e, IsCylinderBase pcode M r x e then
    let c := cylinderCandidate pcode M x h.choose
    c (firstMin fun b₀ => weightNetExportXQ pcode M (c b₀))
  else 0

/-! ## The rule for the stars -/

/-- `c` is the chain `c_q^{(0)}` of [H], Section 4.3, on the star `q` for the local syndrome `r`. -/
structure IsStarBase (r : BDLStepXMZ pcode M → ZMod 2) (q : Q) (c : BDLStepXQ pcode M → ZMod 2) :
    Prop where
  /-- The chain lives on the star `q`. -/
  support : ∀ i, c i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q
  /-- Its syndrome on `q` is `r`. -/
  syndrome_eq : restrictCQ2 pcode M q (syndrome (dualCode (bdlCylinderStepX pcode M)) c) = r
  /-- It vanishes on the hub of layer `0`. -/
  hub : c (Sum.inr (Sum.inl q, 0)) = 0

/-- The cocycle `γ̄_q` that is `1` on all cells of the star `q`. -/
def starCocycle (q : Q) : BDLStepXQ pcode M → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr i => if cQ1OwnerQ pcode M i = q then 1 else 0

/-- The number of violated checks that the chain `c` moves from the stars to the coarse checks. -/
def starExport (c : BDLStepXQ pcode M → ZMod 2) : ℕ :=
  (Finset.univ.filter fun z : BDLCZ2 M_Z => exportQZ pcode M c z ≠ 0).card

/-- The cleaner of the star `q` for the local syndrome `r`, by [H], Lemma 4.2. -/
def starRule (r : BDLStepXMZ pcode M → ZMod 2) (q : Q) : BDLStepXQ pcode M → ZMod 2 :=
  if r = 0 then 0
  else if h : ∃ c, IsStarBase pcode M r q c then
    let c₀ := h.choose
    let c₁ := c₀ + starCocycle pcode M q
    if starExport pcode M c₀ ≤ starExport pcode M c₁ then c₀ else c₁
  else 0

/-! ## The baseline chain of a cylinder exists and is unique -/

variable {pcode M}

omit [Fintype Q] [DecidableEq Q] [Fintype M_Z] [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X] in
/-- Over `ZMod 2`, two functions with sum zero are equal. -/
lemma eq_of_add_eq_zero {ι : Type} {f g : ι → ZMod 2} (h : f + g = 0) : f = g :=
  funext fun i => CharTwo.add_eq_zero.mp (congr_fun h i)

/-- The syndrome on the cylinder `x` depends on the values on `x` only, and it does not see a
coboundary. -/
lemma restrictCX2_syndrome_restrictCX1 (x : M_X) (h : BDLStepXQ pcode M → ZMod 2)
    (d : BDLStepXMX pcode M → ZMod 2) :
    restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M))
      (restrictCX1 pcode M x (h + checkGen (dualCode (bdlCylinderStepX pcode M)) d))) =
    restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) h) := by
  have h1 := restrictCX2_syndrome_add_restrictCX1_eq_zero pcode M x h d
  rw [map_add, restrictCX2_add] at h1
  exact (eq_of_add_eq_zero h1).symm

/-- The restriction to a cylinder keeps zeros. -/
lemma restrictCX1_eq_zero (x : M_X) {g : BDLStepXQ pcode M → ZMod 2} {i : BDLStepXQ pcode M}
    (hi : g i = 0) : restrictCX1 pcode M x g i = 0 := by
  rcases i with i | i
  · change (if cX1OwnerX pcode M i = x then g (Sum.inl i) else 0) = 0
    rw [hi, ite_self]
  · rfl

/-- A chain that vanishes on the radial cells and on the canonical corner segments has no radial
part. -/
lemma apexResidualCocycle_eq_self {e : BDLStepXQ pcode M → ZMod 2}
    (hrad : ∀ v b, e (Sum.inl (Sum.inl (v, b))) = 0)
    (hcor : ∀ (x : M_X) (z : M_Z) (h : ∃ q, pcode.checkX x q ≠ 0 ∧ pcode.checkZ z q ≠ 0)
      (b : Fin 3),
      e (Sum.inl (Sum.inr (Sum.inl (cornerSeg pcode M x
        (WeldedHierarchy.canonicalSquareQ pcode x z h) z
        (WeldedHierarchy.canonicalSquareQ_spec pcode x z h).1
        (WeldedHierarchy.canonicalSquareQ_spec pcode x z h).2, b)))) = 0) :
    apexResidualCocycle pcode M e = e := by
  have hshell : ∀ v b, hRadialShell pcode M e v b = 0 := by
    intro v b
    unfold hRadialShell
    split_ifs with h1
    · split
      · split_ifs with h2
        · exact (congrArg₂ (· + ·) (hrad _ _) (hcor _ _ h2 b)).trans (add_zero _)
        · rfl
      · rfl
    · exact hrad _ _
  have h0 : apexRadialCocycle pcode M e = 0 := by
    funext m
    rcases m with m | ⟨v, b⟩
    · rfl
    · change radialRaySum pcode M e v b = 0
      exact Finset.sum_eq_zero fun _ _ => hshell _ _
  rw [apexResidualCocycle, h0, map_zero, add_zero]

/-- A chain that satisfies the normalization of the baseline chain on each cylinder is its own
residual cocycle. -/
lemma cylinderResidualCocycle_eq_self {e : BDLStepXQ pcode M → ZMod 2}
    (hrad : ∀ v b, e (Sum.inl (Sum.inl (v, b))) = 0)
    (hcor : ∀ (x : M_X) (z : M_Z) (h : ∃ q, pcode.checkX x q ≠ 0 ∧ pcode.checkZ z q ≠ 0)
      (b : Fin 3),
      e (Sum.inl (Sum.inr (Sum.inl (cornerSeg pcode M x
        (WeldedHierarchy.canonicalSquareQ pcode x z h) z
        (WeldedHierarchy.canonicalSquareQ_spec pcode x z h).1
        (WeldedHierarchy.canonicalSquareQ_spec pcode x z h).2, b)))) = 0)
    (hver : ∀ (x : M_X) (h : ∃ q, pcode.checkX x q ≠ 0) (w : Fin 2),
      e (Sum.inl (Sum.inr (Sum.inr (⟨(x, Sum.inl h.choose), h.choose_spec⟩, w)))) = 0) :
    cylinderResidualCocycle pcode M e = e := by
  have h1 := apexResidualCocycle_eq_self hrad hcor
  have h2 : coneLinkVal pcode M e = 0 := by
    funext x w
    unfold coneLinkVal
    split_ifs with h
    · rw [h1]; exact hver x h w
    · rfl
  have h3 : layer1ConeCochain pcode M (coneLinkVal pcode M e) = 0 := by
    funext m
    rcases m with ⟨x, b⟩ | ⟨v, b⟩ <;> simp [layer1ConeCochain, h2]
  rw [cylinderResidualCocycle, h1, h3, map_zero, add_zero]

namespace IsCylinderBase

variable {r r' : BDLStepXMZ pcode M → ZMod 2} {x : M_X} {e e' : BDLStepXQ pcode M → ZMod 2}

/-- A baseline chain vanishes on the cells of the other cylinders. -/
lemma eq_zero_of_ne (he : IsCylinderBase pcode M r x e) {i : BDLCX1 pcode M}
    (hi : cX1OwnerX pcode M i ≠ x) : e (Sum.inl i) = 0 := by
  by_contra h
  obtain ⟨i', h1, h2⟩ := he.support _ h
  exact hi (Sum.inl.inj h1 ▸ h2)

/-- The corner condition holds on all cylinders. -/
lemma corner' (he : IsCylinderBase pcode M r x e) (x' : M_X) (z : M_Z)
    (h : ∃ q, pcode.checkX x' q ≠ 0 ∧ pcode.checkZ z q ≠ 0) (b : Fin 3) :
    e (Sum.inl (Sum.inr (Sum.inl (cornerSeg pcode M x'
      (WeldedHierarchy.canonicalSquareQ pcode x' z h) z
      (WeldedHierarchy.canonicalSquareQ_spec pcode x' z h).1
      (WeldedHierarchy.canonicalSquareQ_spec pcode x' z h).2, b)))) = 0 := by
  by_cases hx : x' = x
  · subst hx; exact he.corner z h b
  · exact he.eq_zero_of_ne hx

/-- The condition at the base point holds on all cylinders. -/
lemma vertical' (he : IsCylinderBase pcode M r x e) (x' : M_X) (h : ∃ q, pcode.checkX x' q ≠ 0)
    (w : Fin 2) :
    e (Sum.inl (Sum.inr (Sum.inr (⟨(x', Sum.inl h.choose), h.choose_spec⟩, w)))) = 0 := by
  by_cases hx : x' = x
  · subst hx; exact he.vertical h w
  · exact he.eq_zero_of_ne hx

lemma add (he : IsCylinderBase pcode M r x e) (he' : IsCylinderBase pcode M r' x e') :
    IsCylinderBase pcode M (r + r') x (e + e') where
  support i hi := by
    by_cases h : e i = 0
    · exact he'.support i fun h' => hi (by rw [Pi.add_apply, h, h', add_zero])
    · exact he.support i h
  syndrome_eq := by rw [map_add, restrictCX2_add, he.syndrome_eq, he'.syndrome_eq]
  radial v b := by rw [Pi.add_apply, he.radial, he'.radial, add_zero]
  corner z h b := by rw [Pi.add_apply, he.corner, he'.corner, add_zero]
  vertical h w := by rw [Pi.add_apply, he.vertical, he'.vertical, add_zero]

/-- The baseline chain of a local syndrome is unique. Here the code has the properties of the codes
of the hierarchy: an `X`-check and a `Z`-check have at most two qubits in common, and the link of
each `X`-check is connected. -/
theorem unique
    (hov : ∀ x z,
      (Finset.univ.filter fun q => pcode.checkX x q ≠ 0 ∧ pcode.checkZ z q ≠ 0).card ≤ 2)
    (hconn : HasConnectedXLinks pcode) (he : IsCylinderBase pcode M r x e)
    (he' : IsCylinderBase pcode M r x e') : e = e' := by
  have hd := he.add he'
  have hr : r + r = 0 := funext fun i => CharTwo.add_self_eq_zero (r i)
  rw [hr] at hd
  have hself := cylinderResidualCocycle_eq_self hd.radial hd.corner' hd.vertical'
  have hsyn : ∀ m : BDLCX2 pcode M, cX2OwnerX pcode M m = x →
      syndrome (dualCode (bdlCylinderStepX pcode M)) (e + e') (Sum.inl m) = 0 := by
    intro m hm
    have h1 := congr_fun hd.syndrome_eq (Sum.inl m)
    have h2 : stepXMZOwnerTanner pcode M (Sum.inl m) ∈
        ({inVX x} : Finset (TannerVertex Q M_Z M_X)) :=
      Finset.mem_singleton.mpr (congrArg inVX hm)
    unfold restrictCX2 restrictStepXMZ at h1
    rwa [ite_eq_left h2] at h1
  apply eq_of_add_eq_zero
  funext i
  rcases i with i | i
  · by_cases hi : cX1OwnerX pcode M i = x
    · have h1 := cylinderResidualCocycle_inl_eq_zero pcode M hov hconn (e + e') x
        (fun seg b h => hsyn (Sum.inl (seg, b)) h) (fun s k b h => hsyn (Sum.inr (s, k, b)) h) i
        (by rw [← hi]; rcases i with _ | _ | _ <;> rfl)
      rwa [hself] at h1
    · exact hd.eq_zero_of_ne hi
  · by_contra h
    obtain ⟨_, h1, -⟩ := hd.support _ h
    exact Sum.inr_ne_inl h1

/-- The candidate of a baseline chain for the reference layer `b₀` is the chain `cylCleanerCand` of
Hayden's formalization. -/
lemma cylinderCandidate_eq (he : IsCylinderBase pcode M r x e) (b₀ : Fin 3) :
    cylinderCandidate pcode M x e b₀ = cylCleanerCand pcode M b₀ e x := by
  have h1 := apexResidualCocycle_eq_self he.radial he.corner'
  have h2 : rimCochain pcode M b₀ e = outerVertCancelCochain pcode M b₀ e := by
    funext m
    rcases m with m | ⟨v, b⟩
    · rfl
    · by_cases hv : v.val.2 = Fin.last M
      · refine (ite_eq_left hv).trans (Eq.trans ?_ (ite_eq_left hv).symm)
        rw [h1]
        fin_cases b₀ <;> fin_cases b <;>
          first
          | exact zero_add _
          | exact add_zero _
          | exact CharTwo.add_self_eq_zero _
          | rfl
          | exact add_comm _ _
      · exact (ite_eq_right hv).trans (ite_eq_right hv).symm
  rw [cylinderCandidate, cylCleanerCand, h1, h2]

end IsCylinderBase

/-- Each local syndrome of a chain has a baseline chain. -/
theorem exists_isCylinderBase (x : M_X) (h : BDLStepXQ pcode M → ZMod 2) :
    ∃ e, IsCylinderBase pcode M
      (restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) h)) x e := by
  refine ⟨restrictCX1 pcode M x (cylinderResidualCocycle pcode M h), ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) hi
    · refine ⟨i, rfl, ?_⟩
      by_contra hx
      exact hi (ite_eq_right hx)
    · exact absurd rfl hi
  · rw [cylinderResidualCocycle, apexResidualCocycle, add_assoc, ← map_add]
    exact restrictCX2_syndrome_restrictCX1 x h _
  · intro v b
    apply restrictCX1_eq_zero
    rw [cylinderResidualCocycle, Pi.add_apply, h1_radial_eq_zero,
      checkGen_dual_layer1ConeCochain_inl, add_zero]
  · intro z hz b
    apply restrictCX1_eq_zero
    rw [cylinderResidualCocycle, Pi.add_apply, checkGen_dual_layer1ConeCochain_inl, add_zero]
    exact h1_cornerSeg_canonical_eq_zero pcode M h x z hz b
  · intro hx w
    apply restrictCX1_eq_zero
    rw [cylinderResidualCocycle, Pi.add_apply, checkGen_dual_layer1ConeCochain_inl]
    change _ + coneLinkVal pcode M h x w = 0
    rw [coneLinkVal, dite_eq_left hx]
    exact CharTwo.add_self_eq_zero _

/-! ## The rule for the cylinders gives valid cleaners -/

omit [Fintype Q] [DecidableEq Q] [Fintype M_Z] [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X] in
/-- The index `firstMin W` is a minimum of `W`, and it is the first one. -/
lemma firstMin_spec (W : Fin 3 → ℕ) :
    (∀ b, W (firstMin W) ≤ W b) ∧ ∀ b < firstMin W, W (firstMin W) < W b := by
  unfold firstMin
  constructor
  · intro b
    fin_cases b <;> split_ifs <;> simp <;> omega
  · intro b
    fin_cases b <;> split_ifs <;> simp <;> omega

/-- The sum of the net exports of the three candidates is at most `4 |r|`. This is the estimate in
the proof of [H], Lemma 4.1. -/
lemma sum_weightNetExportXQ_le
    (hov : ∀ x z,
      (Finset.univ.filter fun q => pcode.checkX x q ≠ 0 ∧ pcode.checkZ z q ≠ 0).card ≤ 2)
    (h : BDLStepXQ pcode M → ZMod 2) (x : M_X) :
    weightNetExportXQ pcode M (cylCleanerCand pcode M 0 h x) +
        weightNetExportXQ pcode M (cylCleanerCand pcode M 1 h x) +
        weightNetExportXQ pcode M (cylCleanerCand pcode M 2 h x) ≤
      4 * syndromeWeightNat
        (restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) h)) := by
  have h1 : weightNetExportXQ pcode M (cylCleanerCand pcode M 0 h x) +
      weightNetExportXQ pcode M (cylCleanerCand pcode M 1 h x) +
      weightNetExportXQ pcode M (cylCleanerCand pcode M 2 h x) ≤
      4 * ((∑ i : ActiveZ pcode, wt3Cyl (cylHorizVecX pcode M h x i)) +
        ∑ i : ActiveZ pcode, wt2Cyl (cylCollarVecX pcode M h x i)) := by
    rw [weightNetExportXQ_cylCleanerCand_eq_sum, weightNetExportXQ_cylCleanerCand_eq_sum,
      weightNetExportXQ_cylCleanerCand_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => cyl_sector_pointwise_bound _ _
  have h2 := sum_wt3Cyl_le_card_sector pcode M hov h x
  have h3 := sum_wt2Cyl_le_card_collar pcode M h x
  have h4 := weightCX2OnCyl_eq_card_add_card pcode M
    (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x
  rw [weightCX2OnCyl] at h4
  omega

/-- The zero chain is a valid cleaner for the zero syndrome. -/
lemma isValidCylinderCleaner_zero (x : M_X) : IsValidCylinderCleaner pcode M 0 x 0 := by
  refine ⟨fun _ h => absurd rfl h, ?_, ?_⟩
  · funext m
    simp [restrictCX2, restrictStepXMZ]
  · have h1 : exportXQ pcode M 0 = 0 := by
      funext m; rw [exportXQ_apply]; exact Finset.sum_eq_zero fun _ _ => mul_zero _
    simp [weightNetExportXQ, h1]

/-- The cleaner of `x` lives on `x`. -/
lemma cylinderRule_support (r : BDLStepXMZ pcode M → ZMod 2) (x : M_X) (i : BDLStepXQ pcode M)
    (hi : cylinderRule pcode M r x i ≠ 0) : ∃ i', i = Sum.inl i' ∧ cX1OwnerX pcode M i' = x := by
  unfold cylinderRule at hi
  split_ifs at hi with h0 h
  · exact absurd rfl hi
  · rcases i with i | i
    · refine ⟨i, rfl, ?_⟩
      by_contra hx
      exact hi (ite_eq_right hx)
    · exact absurd rfl hi
  · exact absurd rfl hi

/-- [H], Lemma 4.1: the cleaner of a cylinder is valid. -/
theorem cylinderRule_valid
    (hov : ∀ x z,
      (Finset.univ.filter fun q => pcode.checkX x q ≠ 0 ∧ pcode.checkZ z q ≠ 0).card ≤ 2)
    (r : BDLStepXMZ pcode M → ZMod 2) (x : M_X) (hr : ∃ u, IsValidCylinderCleaner pcode M r x u) :
    IsValidCylinderCleaner pcode M r x (cylinderRule pcode M r x) := by
  by_cases h0 : r = 0
  · subst h0
    rw [cylinderRule, ite_eq_left rfl]
    exact isValidCylinderCleaner_zero x
  have h : ∃ e, IsCylinderBase pcode M r x e := by
    obtain ⟨u, -, hu, -⟩ := hr
    rw [← hu]
    exact exists_isCylinderBase x u
  refine ⟨cylinderRule_support r x, ?_⟩
  have he := h.choose_spec
  rw [cylinderRule, ite_eq_right h0, dite_eq_left h]
  generalize h.choose = e at he
  simp only [he.cylinderCandidate_eq]
  constructor
  · have h1 := restrictCX2_syndrome_add_cylCleanerCand_eq_zero pcode M
      (firstMin fun b₀ => weightNetExportXQ pcode M (cylCleanerCand pcode M b₀ e x)) e x
    rw [map_add, restrictCX2_add, he.syndrome_eq] at h1
    exact (eq_of_add_eq_zero h1).symm
  · have h1 := sum_weightNetExportXQ_le hov e x
    rw [he.syndrome_eq] at h1
    have h2 := (firstMin_spec fun b₀ => weightNetExportXQ pcode M (cylCleanerCand pcode M b₀ e x)).1
    have h3 := h2 0
    have h4 := h2 1
    have h5 := h2 2
    omega

/-! ## The two chains on a star -/

/-- The all-ones cocycle has no syndrome on its star. -/
lemma restrictCQ2_syndrome_starCocycle (q : Q) : restrictCQ2 pcode M q
    (syndrome (dualCode (bdlCylinderStepX pcode M)) (starCocycle pcode M q)) = 0 := by
  have h0 : cylinderResidualCocycle pcode M 0 = 0 :=
    cylinderResidualCocycle_eq_self (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  have h1 : starCocycle pcode M q = starCleanerCandidate1 pcode M 0 q := by
    funext i
    rcases i with i | ⟨u, b⟩
    · rfl
    · by_cases hu : xq0OwnerQ pcode M u = q <;>
        simp [starCocycle, starCleanerCandidate1, h0, cQ1OwnerQ, hu]
  rw [h1, restrictCQ2_syndrome_starCleanerCandidate1_eq pcode M 0 q fun _ _ _ _ => by rw [h0]; rfl,
    map_zero]
  funext m
  simp [restrictCQ2, restrictStepXMZ]

/-- The all-ones cocycle lives on its star. -/
lemma starCocycle_support (q : Q) (i : BDLStepXQ pcode M) (hi : starCocycle pcode M q i ≠ 0) :
    ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q := by
  rcases i with i | i
  · exact absurd rfl hi
  · refine ⟨i, rfl, ?_⟩
    by_contra hq
    exact hi (ite_eq_right hq)

/-- A sum of two chains on the star `q` lives on `q`. -/
lemma star_support_add {q : Q} {c v : BDLStepXQ pcode M → ZMod 2}
    (hc : ∀ i, c i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q)
    (hv : ∀ i, v i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q) :
    ∀ i, (c + v) i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q := by
  intro i hi
  by_cases h : c i = 0
  · exact hv i fun h' => hi (by rw [Pi.add_apply, h, h', add_zero])
  · exact hc i h

/-- If `q` belongs to a `Z`-check, then a chain on the star `q` without syndrome there is constant
on the star. -/
lemma star_const {q : Q} (hq : ∃ z, pcode.checkZ z q ≠ 0) {d : BDLStepXQ pcode M → ZMod 2}
    (hd : ∀ i, d i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q)
    (hs : restrictCQ2 pcode M q (syndrome (dualCode (bdlCylinderStepX pcode M)) d) = 0)
    (i : BDLCQ1 pcode M) (hi : cQ1OwnerQ pcode M i = q) :
    d (Sum.inr i) = d (Sum.inr (Sum.inl q, 0)) := by
  have hinl : ∀ i, d (Sum.inl i) = 0 := by
    intro i
    by_contra h
    obtain ⟨_, h1, -⟩ := hd _ h
    exact Sum.inl_ne_inr h1
  have hself : cylinderResidualCocycle pcode M d = d :=
    cylinderResidualCocycle_eq_self (fun _ _ => hinl _) (fun _ _ _ _ => hinl _) fun _ _ _ => hinl _
  have hsyn : ∀ m : BDLCQ2 pcode M, cQ2OwnerQ pcode M m = q →
      syndrome (dualCode (bdlCylinderStepX pcode M)) d (Sum.inr (Sum.inl m)) = 0 := by
    intro m hm
    have h1 := congr_fun hs (Sum.inr (Sum.inl m))
    have h2 : stepXMZOwnerTanner pcode M (Sum.inr (Sum.inl m)) ∈
        ({inVQ q} : Finset (TannerVertex Q M_Z M_X)) := Finset.mem_singleton.mpr (congrArg inVQ hm)
    unfold restrictCQ2 restrictStepXMZ at h1
    rwa [ite_eq_left h2] at h1
  have harm : ∀ (a : ActiveZ pcode), a.val.1 = q → ∀ b k,
      d (Sum.inr (armStart pcode M a k, b)) = d (Sum.inr (Sum.inl q, b)) ∧
      d (Sum.inr (armEnd pcode M a k, b)) = d (Sum.inr (Sum.inl q, b)) := by
    intro a ha b k
    have h1 := cylinderResidualCocycle_arm_eq_center pcode M d a b
      (fun _ _ _ _ => by rw [hself]; exact hinl _) (fun k' => hsyn (Sum.inl (a, k', b)) ha) k
    rwa [hself, ha] at h1
  have htip : ∀ (a : ActiveZ pcode), a.val.1 = q → ∀ b,
      d (Sum.inr (Sum.inr (Sum.inr a), b)) = d (Sum.inr (Sum.inl q, b)) := by
    intro a ha b
    have h1 : armEnd pcode M a (Fin.last M) = Sum.inr (Sum.inr a) :=
      dite_eq_right (Nat.lt_irrefl M)
    rw [← h1]
    exact (harm a ha b _).2
  have hhub : ∀ b, d (Sum.inr (Sum.inl q, b)) = d (Sum.inr (Sum.inl q, 0)) := by
    obtain ⟨z, hz⟩ := hq
    intro b
    refine Fin.cases rfl (fun w => ?_) b
    have h1 := cylinderResidualCocycle_vertical_const pcode M d ⟨(q, z), hz⟩ w
      (fun _ _ _ _ => by rw [hself]; exact hinl _) (hsyn (Sum.inr (⟨(q, z), hz⟩, w)) rfl)
    rw [hself, htip ⟨(q, z), hz⟩ rfl, htip ⟨(q, z), hz⟩ rfl] at h1
    exact h1.symm
  obtain ⟨u, b⟩ := i
  rcases u with q' | ⟨a, j⟩ | a
  · obtain rfl : q' = q := hi
    exact hhub b
  · exact (harm a hi b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).1.trans (hhub b)
  · exact (htip a hi b).trans (hhub b)

/-- A chain on `q` without syndrome on `q` is zero or the all-ones cocycle. This is [H], Lemma
3.6(b) in degree one. -/
lemma eq_zero_or_eq_starCocycle {q : Q} (hq : ∃ z, pcode.checkZ z q ≠ 0)
    {d : BDLStepXQ pcode M → ZMod 2}
    (hd : ∀ i, d i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q)
    (hs : restrictCQ2 pcode M q (syndrome (dualCode (bdlCylinderStepX pcode M)) d) = 0) :
    d (Sum.inr (Sum.inl q, 0)) = 0 ∧ d = 0 ∨
      d (Sum.inr (Sum.inl q, 0)) = 1 ∧ d = starCocycle pcode M q := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hout : ∀ i, cQ1OwnerQ pcode M i ≠ q → d (Sum.inr i) = 0 := by
    intro i hi
    by_contra h
    obtain ⟨i', h1, h2⟩ := hd _ h
    exact hi (Sum.inr.inj h1 ▸ h2)
  have hinl : ∀ i, d (Sum.inl i) = 0 := by
    intro i
    by_contra h
    obtain ⟨_, h1, -⟩ := hd _ h
    exact Sum.inl_ne_inr h1
  have hon := star_const hq hd hs
  refine (h01 (d (Sum.inr (Sum.inl q, 0)))).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩
  · funext i
    rcases i with i | i
    · exact hinl i
    · by_cases hi : cQ1OwnerQ pcode M i = q
      · exact (hon i hi).trans h
      · exact hout i hi
  · funext i
    rcases i with i | i
    · exact hinl i
    · by_cases hi : cQ1OwnerQ pcode M i = q
      · exact ((hon i hi).trans h).trans (ite_eq_left hi).symm
      · exact (hout i hi).trans (ite_eq_right hi).symm

namespace IsStarBase

variable {r : BDLStepXMZ pcode M → ZMod 2} {q : Q} {c v : BDLStepXQ pcode M → ZMod 2}

/-- There are exactly two chains on the star `q` with a given syndrome there: the chain that
vanishes on the hub of layer `0`, and its complement. -/
theorem eq_or_eq (hc : IsStarBase pcode M r q c) (hq : ∃ z, pcode.checkZ z q ≠ 0)
    (hv : ∀ i, v i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q)
    (hs : restrictCQ2 pcode M q (syndrome (dualCode (bdlCylinderStepX pcode M)) v) = r) :
    v = c ∨ v = c + starCocycle pcode M q := by
  have hr : r + r = 0 := funext fun i => CharTwo.add_self_eq_zero (r i)
  have h1 := eq_zero_or_eq_starCocycle hq (star_support_add hc.support hv)
    (by rw [map_add, restrictCQ2_add, hc.syndrome_eq, hs, hr])
  refine h1.imp (fun h => (eq_of_add_eq_zero h.2).symm) fun h => ?_
  rw [← h.2, ← add_assoc]
  exact (add_eq_right.mpr (funext fun i => CharTwo.add_self_eq_zero (c i))).symm

/-- The chain that vanishes on the hub of layer `0` is unique, if `q` belongs to a `Z`-check. In the
codes of the hierarchy this is so for each qubit. -/
theorem unique (hc : IsStarBase pcode M r q c) (hq : ∃ z, pcode.checkZ z q ≠ 0)
    (hv : IsStarBase pcode M r q v) : c = v := by
  rcases hc.eq_or_eq hq hv.support hv.syndrome_eq with h | h
  · exact h.symm
  · have h1 := hv.hub
    rw [h, Pi.add_apply, hc.hub, zero_add] at h1
    exact absurd ((ite_eq_left rfl).symm.trans h1) one_ne_zero

/-- The complement has the same syndrome. -/
lemma syndrome_add_starCocycle (hc : IsStarBase pcode M r q c) :
    restrictCQ2 pcode M q (syndrome (dualCode (bdlCylinderStepX pcode M))
      (c + starCocycle pcode M q)) = r := by
  rw [map_add, restrictCQ2_add, restrictCQ2_syndrome_starCocycle, hc.syndrome_eq, add_zero]

end IsStarBase

/-- If a local syndrome is the syndrome of a chain on the star `q`, then it is the syndrome of a
chain on `q` that vanishes on the hub of layer `0`. -/
theorem exists_isStarBase {r : BDLStepXMZ pcode M → ZMod 2} {q : Q} {v : BDLStepXQ pcode M → ZMod 2}
    (hv : ∀ i, v i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q)
    (hs : restrictCQ2 pcode M q (syndrome (dualCode (bdlCylinderStepX pcode M)) v) = r) :
    ∃ c, IsStarBase pcode M r q c := by
  by_cases h : v (Sum.inr (Sum.inl q, 0)) = 0
  · exact ⟨v, hv, hs, h⟩
  · have h01 : ∀ a : ZMod 2, a ≠ 0 → a + 1 = 0 := by decide
    refine ⟨v + starCocycle pcode M q, star_support_add hv (starCocycle_support q), ?_, ?_⟩
    · rw [map_add, restrictCQ2_add, restrictCQ2_syndrome_starCocycle, hs, add_zero]
    · rw [Pi.add_apply]
      exact (congrArg _ (ite_eq_left rfl)).trans (h01 _ h)

/-! ## The rule for the stars gives valid cleaners -/

/-- The zero chain is a valid cleaner for the zero syndrome. -/
lemma isValidStarCleaner_zero (q : Q) : IsValidStarCleaner pcode M 0 q 0 := by
  refine ⟨fun _ h => absurd rfl h, ?_, ?_⟩
  · funext m
    simp [restrictCQ2, restrictStepXMZ]
  · have h1 : exportQZ pcode M 0 = 0 := by
      funext m; rw [exportQZ_apply]; exact Finset.sum_eq_zero fun _ _ => mul_zero _
    simp [h1]

/-- If `q` belongs to no `Z`-check, then a chain on `q` moves nothing to the coarse checks. -/
lemma starExport_eq_zero {q : Q} (hq : ¬∃ z, pcode.checkZ z q ≠ 0) {c : BDLStepXQ pcode M → ZMod 2}
    (hc : ∀ i, c i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q) :
    starExport pcode M c = 0 := by
  have h1 : exportQZ pcode M c = 0 := by
    funext m
    rw [exportQZ_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, b⟩ := i
    rcases u with q' | p | a
    · exact zero_mul _
    · exact zero_mul _
    · have h2 : c (Sum.inr (Sum.inr (Sum.inr a), b)) = 0 := by
        by_contra h
        obtain ⟨i', h3, h4⟩ := hc _ h
        have h5 : a.val.1 = q := by rw [← Sum.inr.inj h3] at h4; exact h4
        exact hq ⟨a.val.2, h5 ▸ a.property⟩
      rw [h2, mul_zero]
  simp [starExport, h1]

/-- The cleaner of `q` lives on `q`. -/
lemma starRule_support (r : BDLStepXMZ pcode M → ZMod 2) (q : Q) (i : BDLStepXQ pcode M)
    (hi : starRule pcode M r q i ≠ 0) : ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ pcode M i' = q := by
  unfold starRule at hi
  dsimp only at hi
  split_ifs at hi with h0 h h1
  · exact absurd rfl hi
  · exact h.choose_spec.support i hi
  · exact star_support_add h.choose_spec.support (starCocycle_support q) i hi
  · exact absurd rfl hi

/-- [H], Lemma 4.2: the cleaner of a star is valid. -/
theorem starRule_valid (r : BDLStepXMZ pcode M → ZMod 2) (q : Q)
    (hr : ∃ v, IsValidStarCleaner pcode M r q v) :
    IsValidStarCleaner pcode M r q (starRule pcode M r q) := by
  by_cases h0 : r = 0
  · subst h0
    rw [starRule, ite_eq_left rfl]
    exact isValidStarCleaner_zero q
  obtain ⟨v, hv, hs, hw⟩ := hr
  have h := exists_isStarBase hv hs
  refine ⟨starRule_support r q, ?_⟩
  have hc := h.choose_spec
  rw [starRule, ite_eq_right h0, dite_eq_left h]
  generalize h.choose = c at hc
  have hmin : min (starExport pcode M c) (starExport pcode M (c + starCocycle pcode M q)) ≤
      starExport pcode M v := by
    by_cases hq : ∃ z, pcode.checkZ z q ≠ 0
    · rcases hc.eq_or_eq hq hv hs with h1 | h1
      · rw [h1]; exact min_le_left _ _
      · rw [h1]; exact min_le_right _ _
    · rw [starExport_eq_zero hq hc.support]
      exact (min_le_left _ _).trans (Nat.zero_le _)
  change 3 * starExport pcode M v ≤ _ at hw
  change _ ∧ 3 * starExport pcode M _ ≤ _
  dsimp only
  split_ifs with h1
  · rw [min_eq_left h1] at hmin
    exact ⟨hc.syndrome_eq, by omega⟩
  · rw [min_eq_right (by omega)] at hmin
    exact ⟨hc.syndrome_add_starCocycle, by omega⟩

/-! ## The cleaners of the decoder -/

/-- The local cleaners of Hayden's decoder, by the explicit rule of Lemmas 4.1 and 4.2 of [H]. -/
@[instance_reducible]
def haydenCleaners : LocalCleaners where
  step pcode M :=
    { cylinder := cylinderRule pcode M
      cylinder_zero := fun _ => ite_eq_left rfl
      cylinder_support := cylinderRule_support
      cylinder_valid := cylinderRule_valid
      star := starRule pcode M
      star_zero := fun _ => ite_eq_left rfl
      star_support := starRule_support
      star_valid := starRule_valid }

/-! ## The chains in the rule are unique

In the steps of the hierarchy the chains in the rule are unique. All codes of the hierarchy and
their duals satisfy the hypothesis `HasBDLConeInvariants`, by `hasBDLConeInvariants_bdlHalfStep` and
`hasBDLConeInvariants_dualBundled` in Hayden's formalization.

Two details that [H] leaves open are fixed inside the definition. The base point of the rim is
chosen by `Exists.choose` in `IsCylinderBase.vertical`. The canonical corner segment belongs to the
qubit `canonicalSquareQ` of Hayden's formalization. This is the qubit with the smallest key, and
`Classical.choose` picks one if two qubits have the same key. The theorem
`uniform_storage_of_cleaners` covers every choice of the two details. -/

/-- In a step of the hierarchy, each local syndrome of a chain on a cylinder has exactly one
baseline chain. -/
theorem existsUnique_isCylinderBase {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) (M : ℕ)
    (x : B.M_X) (h : BDLStepXQ (bdlPerturbedOfBundled B) M → ZMod 2) :
    ∃! e, IsCylinderBase (bdlPerturbedOfBundled B) M (restrictCX2 (bdlPerturbedOfBundled B) M x
      (syndrome (dualCode (bdlCylinderStepX (bdlPerturbedOfBundled B) M)) h)) x e := by
  obtain ⟨e, he⟩ := exists_isCylinderBase (pcode := bdlPerturbedOfBundled B) (M := M) x h
  exact ⟨e, he, fun e' he' => he'.unique hB.1.2 hB.2.2.2.2.1 he⟩

/-- In a step of the hierarchy, each local syndrome of a chain on a star has exactly one chain that
vanishes on the hub of layer `0`. -/
theorem existsUnique_isStarBase {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) {M : ℕ}
    {q : B.Q} {v : BDLStepXQ (bdlPerturbedOfBundled B) M → ZMod 2}
    (hv : ∀ i, v i ≠ 0 → ∃ i', i = Sum.inr i' ∧ cQ1OwnerQ (bdlPerturbedOfBundled B) M i' = q) :
    ∃! c, IsStarBase (bdlPerturbedOfBundled B) M (restrictCQ2 (bdlPerturbedOfBundled B) M q
      (syndrome (dualCode (bdlCylinderStepX (bdlPerturbedOfBundled B) M)) v)) q c := by
  obtain ⟨c, hc⟩ := exists_isStarBase hv rfl
  exact ⟨c, hc, fun c' hc' => hc'.unique (hB.2.2.2.1.2 q) hc⟩

end SharedBath
