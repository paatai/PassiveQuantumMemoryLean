import SharedBath.TowerStep

/-!
# The towers over the memory are good

This file proves that the towers `memoryTowerX k` and `memoryTowerZ k` have the properties collected
in `Tower.Good`, with the constant `54`. The proof is an induction over the welding steps.

* The one-level tower over the checks of the seed is good with the constant `11`.
* A parity step increases the constant by `11`, because the coarse syndrome has at most as many
  violated checks as the fine one.
* A cleaned step turns the constant `54` into `43`, because the coarse syndrome has at most `16/27`
  times as many violated checks as the fine one, and `16 * 54 + 27 * 11 = 27 * 43`.

Hence the constants `43` and `54` alternate.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace TowerGood

/-- A larger constant is allowed. -/
theorem mono {B : BundledCSSCode3D} {T : Tower B} {W W' : ℕ} (h : T.Good W)
    (hW : W ≤ W') : T.Good W' :=
  { h with card_act_le := fun e => (h.card_act_le e).trans (Nat.mul_le_mul_right _ hW) }

/-- The vertices of the one-level tower that are violated are the violated checks. -/
theorem mem_base_act {B : BundledCSSCode3D} (S : B.M_X → ZMod 2) (x : B.M_X) :
    x ∈ (Tower.base B).act S ↔ S x ≠ 0 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

/-- The one-level tower over at most `32` checks is good. -/
theorem base_good (B : BundledCSSCode3D) (hB : Fintype.card B.M_X ≤ 32) :
    (Tower.base B).Good 11 where
  symm := fun _ _ h => h
  degree_le := fun _ => (Finset.card_le_univ _).trans (hB.trans (by omega))
  top_degree_le := fun _ => (Finset.card_le_univ _).trans (hB.trans (by omega))
  top_injective := Function.injective_id
  top_mem_act := mem_base_act
  restrict := by
    intro e G hG hGc
    rcases G.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · have h₀ : ∀ x, syndrome B.code 0 x = 0 := fun x => by rw [map_zero]; rfl
      refine ⟨0, ?_, fun x hx => absurd (h₀ x) hx⟩
      rw [h]
      exact Finset.eq_empty_of_forall_notMem fun x hx => (mem_base_act _ x).1 hx (h₀ x)
    · exact ⟨e, Finset.Subset.antisymm (fun v hv => hGc u hu v hv trivial) hG, fun _ h => h⟩
  card_act_le := fun e => Nat.le_refl (11 * syndromeWeightNat (syndrome B.code e))
  gen_le := by
    intro e v hv
    have h : 0 < syndromeWeightNat (syndrome B.code e) := Finset.card_pos.2 ⟨v, hv⟩
    change (27 / 16 : ℝ) ^ 0 ≤ _
    rw [pow_zero]
    exact_mod_cast h
  syndrome_recover := by
    intro e
    have h : ∃ e', syndrome B.code e' = syndrome B.code e := ⟨e, rfl⟩
    have h' : (Tower.base B).recover (syndrome B.code e) = h.choose := dite_eq_left h
    rw [h']
    exact h.choose_spec

/-! ## Extension by one level -/

/-- The tower over the checks of `B'` that adds one level to a tower over the checks of `B`. The
number `g` is `1` for a cleaned step and `0` for a parity step. The decidability instance `dec` is a
parameter, because the two types of steps use different instances. -/
def extend {B B' : BundledCSSCode3D} (T : Tower B) (dec : DecidableEq (T.V ⊕ B'.M_X))
    (Link : B.M_X → B'.M_X → Prop) (coarse : (B'.M_X → ZMod 2) → B.M_X → ZMod 2) (g : ℕ)
    (recover : (B'.M_X → ZMod 2) → B'.Q → ZMod 2) : Tower B' where
  V := T.V ⊕ B'.M_X
  decidableEqV := dec
  Adj := StepGraphAdj T.Adj T.top Link
  top := Sum.inr
  act S := extendHierClusterSupport (T.act (coarse S)) S
  gen := Sum.elim (fun v => T.gen v + g) fun _ => 0
  recover := recover

/-- The number `a + s` of violated checks at all levels, in terms of the numbers `c` and `s` of
violated coarse and fine checks. -/
private theorem card_arith {p q W W' a c s : ℕ} (hp : 0 < p) (hW : q * W + 11 * p ≤ p * W')
    (h₀ : 11 * a ≤ W * c) (h₁ : p * c ≤ q * s) : 11 * (a + s) ≤ W' * s := by
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc p * (11 * (a + s)) = p * (11 * a) + 11 * p * s := by ring
    _ ≤ p * (W * c) + 11 * p * s := by gcongr
    _ = W * (p * c) + 11 * p * s := by ring
    _ ≤ W * (q * s) + 11 * p * s := by gcongr
    _ = (q * W + 11 * p) * s := by ring
    _ ≤ p * W' * s := by gcongr
    _ = p * (W' * s) := by ring

/-- The lower bound `(27/16)^n` on the number `c` of violated coarse checks gives the lower bound
`(27/16)^(n+g)` on the number `s` of violated fine checks. -/
private theorem pow_arith {p q g n c s : ℕ} (hp : 0 < p) (hg : (27 / 16 : ℝ) ^ g * q ≤ p)
    (h₀ : (27 / 16 : ℝ) ^ n ≤ c) (h₁ : p * c ≤ q * s) : (27 / 16 : ℝ) ^ (n + g) ≤ s := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h₁' : (p : ℝ) * c ≤ q * s := by exact_mod_cast h₁
  refine le_of_mul_le_mul_left ?_ hp'
  calc (p : ℝ) * (27 / 16) ^ (n + g) = (27 / 16) ^ g * (p * (27 / 16) ^ n) := by
        rw [pow_add]
        ring
    _ ≤ (27 / 16) ^ g * (p * c) := by gcongr
    _ ≤ (27 / 16) ^ g * (q * s) := by gcongr
    _ = (27 / 16) ^ g * q * s := by ring
    _ ≤ p * s := by gcongr

open Classical in
/-- If a tower is good and one more level is added by a step with the contraction factor `q / p`,
then the new tower is good. -/
theorem extend_good {B B' : BundledCSSCode3D} {T : Tower B} {W W' : ℕ} (hT : T.Good W)
    {dec : DecidableEq (T.V ⊕ B'.M_X)} {Link : B.M_X → B'.M_X → Prop}
    {coarse : (B'.M_X → ZMod 2) → B.M_X → ZMod 2} {p q g : ℕ}
    (hstep : TowerStep.IsStep Link coarse (fun S => ∃ e, syndrome B.code e = S)
      (fun S => ∃ e, syndrome B'.code e = S) p q)
    (hp : 0 < p) (hW : q * W + 11 * p ≤ p * W') (hg : (27 / 16 : ℝ) ^ g * q ≤ p)
    (h_down : ∀ a, (Finset.univ.filter fun x => Link x a).card ≤ 32)
    (h_up : ∀ x, (Finset.univ.filter fun a => Link x a).card ≤
      41 * WeldedHierarchy.bdlSingleStepFactor)
    {recover : (B'.M_X → ZMod 2) → B'.Q → ZMod 2}
    (h_recover : ∀ e, syndrome B'.code (recover (syndrome B'.code e)) = syndrome B'.code e) :
    (extend T dec Link coarse g recover).Good W' where
  symm := stepGraphAdj_symm hT.symm
  degree_le := by
    rintro (u | a)
    · have h := card_filter_stepGraphAdj_inl_le T.Adj T.top hT.top_injective Link
        (D_top := 32 + 1312 * WeldedHierarchy.bdlSingleStepFactor)
        (D_up := 41 * WeldedHierarchy.bdlSingleStepFactor)
        (fun v => (hT.degree_le v).trans (by omega)) hT.top_degree_le h_up u
      exact h.trans (by omega)
    · have h := card_filter_stepGraphAdj_inr_le T.Adj T.top Link h_down h_up a
      exact h.trans (by omega)
  top_degree_le := fun a =>
    (card_filter_stepGraphAdj_inr_le T.Adj T.top Link h_down h_up a).trans (by omega)
  top_injective := Sum.inr_injective
  top_mem_act := fun S x => TowerStep.inr_mem_extend
  restrict := by
    intro e G hG hGc
    obtain ⟨S', ⟨e', he'⟩, hact, hsub⟩ := hstep.restrict hT.top_mem_act
      (by
        rintro S ⟨e₀, rfl⟩ G₀ hG₀ hGc₀
        obtain ⟨e₁, h₁, -⟩ := hT.restrict e₀ G₀ hG₀ hGc₀
        exact ⟨_, ⟨e₁, rfl⟩, h₁⟩)
      ⟨e, rfl⟩ hG hGc
    subst he'
    exact ⟨e', hact, hsub⟩
  card_act_le := by
    intro e
    obtain ⟨e₀, he₀⟩ := hstep.coarse_mem _ ⟨e, rfl⟩
    have h₀ := hT.card_act_le e₀
    rw [he₀] at h₀
    change 11 * (extendHierClusterSupport (T.act (coarse (syndrome B'.code e)))
      (syndrome B'.code e)).card ≤ _
    rw [card_extendHierClusterSupport]
    exact card_arith hp hW h₀ (hstep.weight_le _ ⟨e, rfl⟩)
  gen_le := by
    rintro e (v | a) hv
    · obtain ⟨e₀, he₀⟩ := hstep.coarse_mem _ ⟨e, rfl⟩
      have h₀ := hT.gen_le e₀ v (by rw [he₀]; exact TowerStep.inl_mem_extend.1 hv)
      rw [he₀] at h₀
      exact pow_arith hp hg h₀ (hstep.weight_le _ ⟨e, rfl⟩)
    · have ha : syndrome B'.code e a ≠ 0 := TowerStep.inr_mem_extend.1 hv
      have h : 0 < syndromeWeightNat (syndrome B'.code e) :=
        Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
      change (27 / 16 : ℝ) ^ 0 ≤ _
      rw [pow_zero]
      exact_mod_cast h
  syndrome_recover := h_recover

/-! ## The two types of steps -/

open Classical in
/-- The chain chosen for a violated check joins it to the origin of its cylinder. -/
theorem syndrome_fiberPath {B : BundledCSSCode3D} (h_conn : HasConnectedXLinks B.code)
    {e : FineQ B → ZMod 2} {a : FineX B}
    (ha : syndrome (bdlCylinderStepX (bdlPerturbedOfBundled B) bdlSubdivPred) e a ≠ 0) :
    syndrome (bdlCylinderStepX (bdlPerturbedOfBundled B) bdlSubdivPred) (Tower.fiberPath B a) =
      singleQubit a +
        singleQubit (Sum.inl (stepXMXOwnerX (bdlPerturbedOfBundled B) bdlSubdivPred a, 0)) := by
  have h := primal_cylinder_fiber_zero_spillover_shift (bdlPerturbedOfBundled B) bdlSubdivPred
    h_conn e _ a rfl ha
  have h' : Tower.fiberPath B a = h.choose := dite_eq_left h
  rw [h']
  exact h.choose_spec.2

/-- The recovery map of a good tower is correct on each realizable syndrome. -/
theorem syndrome_recover_of_realizable {B : BundledCSSCode3D} {T : Tower B} {W : ℕ}
    (hT : T.Good W) {S : B.M_X → ZMod 2} (hS : ∃ e, syndrome B.code e = S) :
    syndrome B.code (T.recover S) = S := by
  obtain ⟨e, rfl⟩ := hS
  exact hT.syndrome_recover e

open Classical in
/-- A parity step increases the constant by `11`. -/
theorem parity_good {B : BundledCSSCode3D} (h_inv : HasBDLConeInvariants B) {T : Tower B} {W : ℕ}
    (hT : T.Good W) : (Tower.parity T).Good (W + 11) := by
  have hstep := TowerStep.isStep_parity (bdlPerturbedOfBundled B) bdlSubdivPred h_inv.2.2.2.2.1
  exact extend_good (B' := bdlRandomStepX B) (W' := W + 11) (g := 0) hT hstep one_pos (by omega)
    (by norm_num) (bdlPrimal_down_le B) (bdlPrimal_up_le B h_inv)
    (recover := (Tower.parity T).recover) fun e =>
      TowerStep.syndrome_parity_recover (bdlPerturbedOfBundled B) bdlSubdivPred
        (fun a ha => syndrome_fiberPath h_inv.2.2.2.2.1 ha)
        (syndrome_recover_of_realizable hT (hstep.coarse_mem _ ⟨e, rfl⟩))

open Classical in
/-- A cleaned step replaces the constant `W` by any `W'` with `16 * W + 297 ≤ 27 * W'`. -/
theorem cleaned_good [K : LocalCleaners] {B : BundledCSSCode3D} (h_inv : HasBDLConeInvariants B)
    {T : Tower (dualBundled B)} {W W' : ℕ} (hT : T.Good W) (hW : 16 * W + 11 * 27 ≤ 27 * W') :
    (Tower.cleaned T).Good W' := by
  have hstep := TowerStep.isStep_cleaned (bdlPerturbedOfBundled B) bdlSubdivPred h_inv.1.2
    h_inv.2.2.2.1.2 h_inv.2.2.2.2.1
  exact extend_good (B := dualBundled B) (B' := dualBundled (bdlRandomStepX B)) (W' := W')
    (g := 1) hT hstep (by norm_num) hW (by norm_num) (bdlDual_down_le B h_inv)
    (bdlDual_up_le B h_inv) (recover := (Tower.cleaned T).recover) fun e =>
      syndrome_intactCluster_cleanTwoStageRX_add_liftCylinderLX_eq (bdlPerturbedOfBundled B)
        bdlSubdivPred h_inv.1.2 h_inv.2.2.2.1.2 h_inv.2.2.2.2.1 e _
        (syndrome_recover_of_realizable hT (hstep.coarse_mem _ ⟨e, rfl⟩))

/-! ## The induction over the scales -/

/-- The tower over the `X`-checks after `n` rounds is good with the constant `43`. -/
theorem towerX_good [K : LocalCleaners] (n : ℕ) : (towerX n).Good 43 := by
  induction n with
  | zero => exact mono (base_good _ card_bdlIterated0_le_32.1) (by norm_num)
  | succ n ih =>
    have h_inv := hasBDLConeInvariants_bdlIteratedBundled n
    exact cleaned_good (B := dualBundled (bdlRandomStepX (bdlIteratedBundled n)))
      (hasBDLConeInvariants_dualBundled _ (hasBDLConeInvariants_bdlRandomStepX _ h_inv))
      (parity_good h_inv ih) (by norm_num)

/-- The tower over the `Z`-checks after `n` rounds is good with the constant `54`. -/
theorem towerZ_good [K : LocalCleaners] (n : ℕ) : (towerZ n).Good 54 := by
  induction n with
  | zero => exact mono (base_good _ card_bdlIterated0_le_32.2) (by norm_num)
  | succ n ih =>
    have h_inv := hasBDLConeInvariants_bdlIteratedBundled n
    exact parity_good (B := dualBundled (bdlRandomStepX (bdlIteratedBundled n)))
      (hasBDLConeInvariants_dualBundled _ (hasBDLConeInvariants_bdlRandomStepX _ h_inv))
      (cleaned_good h_inv ih (W' := 43) (by norm_num))

/-- Transport along an equality of bundled codes, for a tower over the `X`-checks. -/
theorem castX_good {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂) {T : Tower B₁} {W : ℕ}
    (hT : T.Good W) : (Tower.castX h T).Good W := by
  subst h
  exact hT

/-- Transport along an equality of bundled codes, for a tower over the `Z`-checks. -/
theorem castZ_good {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂) {T : Tower (dualBundled B₁)} {W : ℕ}
    (hT : T.Good W) : (Tower.castZ h T).Good W := by
  subst h
  exact hT

end TowerGood

/-- The tower over the `X`-checks of the memory is good. -/
theorem memoryTowerX_good [K : LocalCleaners] (k : ℕ) : (memoryTowerX k).Good 54 :=
  TowerGood.mono (TowerGood.castX_good _ (TowerGood.towerX_good (k + 1))) (by norm_num)

/-- The tower over the `Z`-checks of the memory is good. -/
theorem memoryTowerZ_good [K : LocalCleaners] (k : ℕ) : (memoryTowerZ k).Good 54 :=
  TowerGood.castZ_good _ (TowerGood.towerZ_good (k + 1))

end SharedBath
