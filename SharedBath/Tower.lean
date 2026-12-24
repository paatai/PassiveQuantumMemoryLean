import SharedBath.CleanerWitness

/-!
# The cluster hierarchy of a syndrome

The welded code at level `m` is obtained from the surface-code seed by `m` welding steps. For the
syndromes of one type of checks, a welding step acts in one of two ways.

* In a *parity step* the coarse syndrome is the parity of the violated fine checks in each cylinder.
* In a *cleaned step* the coarse syndrome is what the two-stage cleaner leaves. It has at most
  `16/27` times as many violated checks.

`Tower B` records, for the `X`-checks of a code `B`, the resulting multiscale graph. Its vertices
are the checks at all levels at or below `B`. A syndrome `S` determines the set `act S` of its
violated checks at all levels, and a recovery chain `recover S`. For a vertex `v`, `gen v` is the
number of cleaned steps between the top level and the level of `v`.

The `Z`-checks of `B` are the `X`-checks of `dualBundled B`.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder

/-- A multiscale graph under the `X`-checks of the code `B`, with the violated checks at all levels
and a recovery chain for each syndrome. -/
structure Tower (B : BundledCSSCode3D) where
  V : Type
  [fintypeV : Fintype V]
  [decidableEqV : DecidableEq V]
  Adj : V → V → Prop
  /-- The checks of `B`, as vertices of the top level. -/
  top : B.M_X → V
  /-- The violated checks at all levels. -/
  act : (B.M_X → ZMod 2) → Finset V
  /-- The number of cleaned steps between the top level and the level of a vertex. -/
  gen : V → ℕ
  /-- A chain with the given syndrome, for realizable syndromes. -/
  recover : (B.M_X → ZMod 2) → B.Q → ZMod 2

attribute [instance] Tower.fintypeV Tower.decidableEqV

/-- The `X`-checks of `R_X B`. -/
abbrev FineX (B : BundledCSSCode3D) : Type := BDLStepXMX (bdlPerturbedOfBundled B) bdlSubdivPred

/-- The `Z`-checks of `R_X B`. -/
abbrev FineZ (B : BundledCSSCode3D) : Type := BDLStepXMZ (bdlPerturbedOfBundled B) bdlSubdivPred

/-- The qubits of `R_X B`. -/
abbrev FineQ (B : BundledCSSCode3D) : Type := BDLStepXQ (bdlPerturbedOfBundled B) bdlSubdivPred

namespace Tower

open Classical in
/-- The one-level tower. It is used for the surface-code seed. -/
def base (B : BundledCSSCode3D) : Tower B where
  V := B.M_X
  Adj := fun _ _ => True
  top := id
  act S := Finset.univ.filter fun x => S x ≠ 0
  gen _ := 0
  recover S := if h : ∃ e, syndrome B.code e = S then h.choose else 0

open Classical in
/-- A chain inside the cylinder of the fine check `a` whose syndrome is `a` together with the apex
of the cylinder. -/
def fiberPath (B : BundledCSSCode3D) (a : FineX B) : FineQ B → ZMod 2 :=
  if h : ∃ u : FineQ B → ZMod 2,
      (∀ q, u q ≠ 0 → ∃ qX : BDLCX1 (bdlPerturbedOfBundled B) bdlSubdivPred, q = Sum.inl qX ∧
        cX1OwnerX (bdlPerturbedOfBundled B) bdlSubdivPred qX =
          stepXMXOwnerX (bdlPerturbedOfBundled B) bdlSubdivPred a) ∧
      syndrome (bdlCylinderStepX (bdlPerturbedOfBundled B) bdlSubdivPred) u =
        singleQubit a +
          singleQubit (Sum.inl (stepXMXOwnerX (bdlPerturbedOfBundled B) bdlSubdivPred a, 0))
  then h.choose else 0

open Classical in
/-- The tower over the `X`-checks of `R_X B`, obtained from a tower over the `X`-checks of `B`.
Fine checks are joined to the coarse check of their cylinder and to each other. -/
def parity {B : BundledCSSCode3D} (T : Tower B) : Tower (bdlRandomStepX B) where
  V := T.V ⊕ FineX B
  Adj := StepGraphAdj T.Adj T.top (BDLPrimalVertLink B)
  top := Sum.inr
  act S := extendHierClusterSupport
    (T.act (coarsePrimalSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred S)) S
  gen := Sum.elim T.gen fun _ => 0
  recover S := (∑ a : FineX B, if S a ≠ 0 then fiberPath B a else 0) +
    liftCylinderLZ (bdlPerturbedOfBundled B) bdlSubdivPred
      (T.recover (coarsePrimalSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred S))

open Classical in
/-- The tower over the `Z`-checks of `R_X B`, obtained from a tower over the `Z`-checks of `B`.
Fine checks are joined to a coarse check when they lie in its two-hop pool, and to each other when
they lie in a common pool. -/
def cleaned [K : LocalCleaners] {B : BundledCSSCode3D} (T : Tower (dualBundled B)) :
    Tower (dualBundled (bdlRandomStepX B)) where
  V := T.V ⊕ FineZ B
  Adj := StepGraphAdj T.Adj T.top (BDLDualVertLink B)
  top := Sum.inr
  act S := extendHierClusterSupport
    (T.act (rxCleanedCoarseSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred S)) S
  gen := Sum.elim (fun v => T.gen v + 1) fun _ => 0
  recover S := cleanTwoStageRX (bdlPerturbedOfBundled B) bdlSubdivPred S +
    liftCylinderLX (bdlPerturbedOfBundled B) bdlSubdivPred
      (T.recover (rxCleanedCoarseSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred S))

end Tower

/-- The tower over the `X`-checks of the level `2n` code. -/
def towerX [K : LocalCleaners] : (n : ℕ) → Tower (bdlIteratedBundled n)
  | 0 => Tower.base _
  | n + 1 => Tower.cleaned (B := dualBundled (bdlRandomStepX (bdlIteratedBundled n)))
      (Tower.parity (towerX n))

/-- The tower over the `Z`-checks of the level `2n` code. -/
def towerZ [K : LocalCleaners] : (n : ℕ) → Tower (dualBundled (bdlIteratedBundled n))
  | 0 => Tower.base _
  | n + 1 => Tower.parity (B := dualBundled (bdlRandomStepX (bdlIteratedBundled n)))
      (Tower.cleaned (B := bdlIteratedBundled n) (towerZ n))

/-- Transport of a tower over the `X`-checks along an equality of codes. -/
def Tower.castX {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂) (T : Tower B₁) : Tower B₂ := h ▸ T

/-- Transport of a tower over the `Z`-checks along an equality of codes. -/
def Tower.castZ {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂) (T : Tower (dualBundled B₁)) :
    Tower (dualBundled B₂) := h ▸ T

/-- The tower over the `X`-checks of the memory, at level `m = 2k+2`. -/
def memoryTowerX [K : LocalCleaners] (k : ℕ) : Tower (bdlWeldedBundled k) :=
  Tower.castX (bdlIteratedBundled_eq (k + 1)) (towerX (k + 1))

/-- The tower over the `Z`-checks of the memory, at level `m = 2k+2`. -/
def memoryTowerZ [K : LocalCleaners] (k : ℕ) : Tower (dualBundled (bdlWeldedBundled k)) :=
  Tower.castZ (bdlIteratedBundled_eq (k + 1)) (towerZ (k + 1))

/-! ## The two properties of a tower that are used -/

open Classical in
/-- The properties of a tower used in the percolation estimate. The number `W` bounds the ratio
between the number of violated checks at all levels and the number of violated checks at the top
level, in units of `1/11`. -/
structure Tower.Good {B : BundledCSSCode3D} (T : Tower B) (W : ℕ) : Prop where
  symm : ∀ u v, T.Adj u v → T.Adj v u
  degree_le : ∀ v, (Finset.univ.filter fun u => T.Adj v u).card ≤
    32 + 1353 * WeldedHierarchy.bdlSingleStepFactor
  top_degree_le : ∀ x, (Finset.univ.filter fun u => T.Adj (T.top x) u).card ≤
    32 + 1312 * WeldedHierarchy.bdlSingleStepFactor
  top_injective : Function.Injective T.top
  top_mem_act : ∀ S x, T.top x ∈ T.act S ↔ S x ≠ 0
  /-- A union of connected components of the violated checks at all levels is again the set of
  violated checks at all levels of some syndrome, which is a restriction of the given one. -/
  restrict : ∀ e : B.Q → ZMod 2, ∀ G ⊆ T.act (syndrome B.code e),
    (∀ u ∈ G, ∀ v ∈ T.act (syndrome B.code e), T.Adj u v → v ∈ G) →
    ∃ e' : B.Q → ZMod 2, T.act (syndrome B.code e') = G ∧
      ∀ x, syndrome B.code e' x ≠ 0 → syndrome B.code e x ≠ 0
  card_act_le : ∀ e : B.Q → ZMod 2, 11 * (T.act (syndrome B.code e)).card ≤
    W * syndromeWeightNat (syndrome B.code e)
  gen_le : ∀ e : B.Q → ZMod 2, ∀ v ∈ T.act (syndrome B.code e),
    (27 / 16 : ℝ) ^ T.gen v ≤ syndromeWeightNat (syndrome B.code e)
  syndrome_recover : ∀ e : B.Q → ZMod 2,
    syndrome B.code (T.recover (syndrome B.code e)) = syndrome B.code e

/-- Locality of the recovery chain. If two chains differ only in a ball of radius `r`, and neither
syndrome has a violated check in a set `Near` of at most `C₀` vertices with `gen v ≥ (n - 1) / 2`,
then the two recovery chains differ only in the concentric ball of radius `r'`. -/
def Tower.LocalAt {B : BundledCSSCode3D} (T : Tower B) (r r' : ℝ) (C₀ n : ℕ) : Prop :=
  ∀ x0 : Point3D, ∃ Near : Finset T.V, Near.card ≤ C₀ ∧ (∀ v ∈ Near, n ≤ 2 * T.gen v + 1) ∧
    ∀ e e' : B.Q → ZMod 2, (∀ q, e q ≠ e' q → B.code.posQ q ∈ ball3D x0 r) →
      Disjoint Near (T.act (syndrome B.code e)) → Disjoint Near (T.act (syndrome B.code e')) →
      ∀ q, T.recover (syndrome B.code e) q ≠ T.recover (syndrome B.code e') q →
        B.code.posQ q ∈ ball3D x0 r'

end SharedBath
