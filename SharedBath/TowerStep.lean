import SharedBath.Tower

/-!
# One level of the cluster hierarchy

A tower grows by one level in each welding step. This file isolates what is needed about one step.
Each coarse check `x` has a *region*, the set of the fine checks `a` with `Link x a`. A fine
syndrome `S` has a coarse syndrome `coarse S`, and a violated coarse check has a violated fine check
in its region.

The main point is the restriction property `IsStep.restrict`. Let `S` be a realizable syndrome, and
let `G` be a union of connected components of the violated checks at all levels. Restrict `S` to the
fine checks in `G`. The violated fine checks of one region are pairwise adjacent, so all of them
belong to `G` or none of them does. Hence the coarse syndrome of the restriction is the restriction
of the coarse syndrome. By induction over the levels, `G` is the set of the violated checks at all
levels of a realizable syndrome.

The two types of steps are treated at the end of the file. In a *parity step* the region of `x` is
the cylinder of `x`. In a *cleaned step* it is the two-hop pool of `x`.
-/

noncomputable section

namespace SharedBath.TowerStep

open WeldedHierarchy WeldedHierarchy.BDLDecoder

variable {M₀ W V : Type}

/-- `S'` is a restriction of `S` that contains, in the region of each coarse check, either all
violated checks of `S` or none of them. -/
structure IsClosedRestriction (Link : M₀ → W → Prop) (S S' : W → ZMod 2) : Prop where
  sub : ∀ a, S' a ≠ 0 → S a ≠ 0
  closed : ∀ x a b, Link x a → Link x b → S' a ≠ 0 → S b ≠ 0 → S' b ≠ 0

/-- Each syndrome is a closed restriction of itself. -/
theorem IsClosedRestriction.refl (Link : M₀ → W → Prop) (S : W → ZMod 2) :
    IsClosedRestriction Link S S :=
  ⟨fun _ h => h, fun _ _ _ _ _ _ h => h⟩

/-- The properties of a welding step that are used in the induction. Here `R₀` and `R₁` are the
realizable coarse and fine syndromes, and the coarse syndrome has at most `q / p` times as many
violated checks as the fine one. -/
structure IsStep [Fintype M₀] [DecidableEq M₀] [Fintype W] [DecidableEq W]
    (Link : M₀ → W → Prop) (coarse : (W → ZMod 2) → M₀ → ZMod 2)
    (R₀ : (M₀ → ZMod 2) → Prop) (R₁ : (W → ZMod 2) → Prop) (p q : ℕ) : Prop where
  coarse_mem : ∀ S, R₁ S → R₀ (coarse S)
  weight_le : ∀ S, R₁ S → p * syndromeWeightNat (coarse S) ≤ q * syndromeWeightNat S
  coarse_ne_zero_iff : ∀ S S', R₁ S → IsClosedRestriction Link S S' → ∀ x,
    coarse S' x ≠ 0 ↔ coarse S x ≠ 0 ∧ ∃ a, S' a ≠ 0 ∧ Link x a
  mem_of_coarse_mem : ∀ S S', R₁ S → IsClosedRestriction Link S S' → R₀ (coarse S') → R₁ S'

section Extend

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The violated checks at the coarse levels are kept. -/
theorem inl_mem_extend {A : Finset V} {S : W → ZMod 2} {v : V} :
    Sum.inl v ∈ extendHierClusterSupport A S ↔ v ∈ A := by
  simp [extendHierClusterSupport]

/-- The violated checks at the new level are the violated fine checks. -/
theorem inr_mem_extend {A : Finset V} {S : W → ZMod 2} {a : W} :
    Sum.inr a ∈ extendHierClusterSupport A S ↔ S a ≠ 0 := by
  simp [extendHierClusterSupport]

variable [Fintype M₀] [DecidableEq M₀]
variable {Link : M₀ → W → Prop} {coarse : (W → ZMod 2) → M₀ → ZMod 2}
  {R₀ : (M₀ → ZMod 2) → Prop} {R₁ : (W → ZMod 2) → Prop} {p q : ℕ}

/-- A violated coarse check has a violated fine check in its region. -/
theorem IsStep.exists_active (h : IsStep Link coarse R₀ R₁ p q) {S : W → ZMod 2} (hS : R₁ S)
    {x : M₀} (hx : coarse S x ≠ 0) : ∃ a, S a ≠ 0 ∧ Link x a :=
  ((h.coarse_ne_zero_iff S S hS (.refl Link S) x).1 hx).2

/-- The restriction property passes from the coarse levels to the new level: a union of connected
components of the violated checks at all levels is again the set of violated checks at all levels of
a realizable syndrome. -/
theorem IsStep.restrict (h : IsStep Link coarse R₀ R₁ p q)
    {Adj : V → V → Prop} {top : M₀ → V} {act : (M₀ → ZMod 2) → Finset V}
    (top_mem : ∀ S x, top x ∈ act S ↔ S x ≠ 0)
    (restrict : ∀ S, R₀ S → ∀ G ⊆ act S, (∀ u ∈ G, ∀ v ∈ act S, Adj u v → v ∈ G) →
      ∃ S', R₀ S' ∧ act S' = G)
    {S : W → ZMod 2} (hS : R₁ S) {G : Finset (V ⊕ W)}
    (hG : G ⊆ extendHierClusterSupport (act (coarse S)) S)
    (hGc : ∀ u ∈ G, ∀ v ∈ extendHierClusterSupport (act (coarse S)) S,
      StepGraphAdj Adj top Link u v → v ∈ G) :
    ∃ S', R₁ S' ∧ extendHierClusterSupport (act (coarse S')) S' = G ∧
      ∀ a, S' a ≠ 0 → S a ≠ 0 := by
  classical
  let S' : W → ZMod 2 := fun a => if Sum.inr a ∈ G then S a else 0
  have hS' : ∀ a, S' a ≠ 0 ↔ Sum.inr a ∈ G := by
    intro a
    by_cases ha : Sum.inr a ∈ G
    · simp [S', ha, inr_mem_extend.1 (hG ha)]
    · simp [S', ha]
  have hcl : IsClosedRestriction Link S S' := by
    refine ⟨fun a ha => inr_mem_extend.1 (hG ((hS' a).1 ha)), fun x a b hxa hxb ha hb => ?_⟩
    exact (hS' b).2 (hGc _ ((hS' a).1 ha) _ (inr_mem_extend.2 hb) ⟨x, hxa, hxb⟩)
  obtain ⟨S₀, hS₀, hact⟩ := restrict (coarse S) (h.coarse_mem S hS)
    (Finset.univ.filter fun v => Sum.inl v ∈ G)
    (fun v hv => inl_mem_extend.1 (hG (Finset.mem_filter.1 hv).2))
    (fun u hu v hv huv => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hGc _ (Finset.mem_filter.1 hu).2 _ (inl_mem_extend.2 hv) huv⟩)
  have hcoarse : coarse S' = S₀ := by
    funext x
    apply zmod2_eq_of_ne_zero_iff
    rw [h.coarse_ne_zero_iff S S' hS hcl x, ← top_mem S₀ x, hact, Finset.mem_filter]
    constructor
    · rintro ⟨hx, a, ha, hxa⟩
      exact ⟨Finset.mem_univ _, hGc _ ((hS' a).1 ha) _
        (inl_mem_extend.2 ((top_mem _ _).2 hx)) ⟨x, rfl, hxa⟩⟩
    · rintro ⟨-, hx⟩
      have hx' : coarse S x ≠ 0 := (top_mem _ _).1 (inl_mem_extend.1 (hG hx))
      obtain ⟨a, ha, hxa⟩ := h.exists_active hS hx'
      exact ⟨hx', a, (hS' a).2 (hGc _ hx _ (inr_mem_extend.2 ha) ⟨x, rfl, hxa⟩), hxa⟩
  refine ⟨S', h.mem_of_coarse_mem S S' hS hcl (by rw [hcoarse]; exact hS₀), ?_, hcl.sub⟩
  ext v
  rcases v with v | a
  · rw [inl_mem_extend, hcoarse, hact]
    simp
  · rw [inr_mem_extend, hS']

end Extend

/-! ## The two types of steps -/

section Steps

variable {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z] [DecidableEq M_Z]
  [Fintype M_X] [DecidableEq M_X]

/-- In a parity step, a restriction that is closed in each cylinder is closed under the multiscale
connectivity relation with an empty coarse relation. -/
private theorem closed_primal {pcode : CSSCode3D Q M_Z M_X} {M : ℕ}
    {S S' : BDLStepXMX pcode M → ZMod 2} {c₀ : M_X → ZMod 2}
    (h : IsClosedRestriction (fun x a => stepXMXOwnerX pcode M a = x) S S')
    (u v : BDLStepXMX pcode M) (hu : S' u ≠ 0)
    (huv : PrimalMultiscaleConn pcode M (fun _ _ => False) c₀ S u v) : S' v ≠ 0 := by
  induction huv with
  | refl => exact hu
  | tail _ hbc ih =>
    rcases hbc with ⟨_, hc, h_own | ⟨_, _, hF⟩⟩
    · exact h.closed _ _ _ h_own rfl ih hc
    · exact hF.elim

open Classical in
/-- The parity step. The coarse syndrome is the parity of the violated checks in each cylinder, and
it has at most as many violated checks as the fine syndrome. -/
theorem isStep_parity (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (h_conn : HasConnectedXLinks pcode) :
    IsStep (fun x a => stepXMXOwnerX pcode M a = x) (coarsePrimalSyndrome pcode M)
      (fun S => ∃ e, syndrome pcode e = S)
      (fun S => ∃ e, syndrome (bdlCylinderStepX pcode M) e = S) 1 1 where
  coarse_mem := by
    rintro S ⟨e, rfl⟩
    exact ⟨projCylinderLZ pcode M e, (coarseSyndromeStepXMX_syndrome_eq pcode M e).symm⟩
  weight_le := by
    rintro S ⟨e, he⟩
    have h := primal_subsyndrome_step pcode M e S he (fun _ _ => False) S (fun _ h => h)
      (closed_primal (.refl _ S))
    simpa only [one_mul] using h.2.1.2.2
  coarse_ne_zero_iff := by
    rintro S S' ⟨e, he⟩ hcl x
    exact (primal_subsyndrome_step pcode M e S he (fun _ _ => False) S' hcl.sub
      (closed_primal hcl)).1 x
  mem_of_coarse_mem := by
    rintro S S' ⟨e, he⟩ hcl h₀
    exact (isPrimalCylinderClusterStep_realizable_and_weight pcode M h_conn
      (primal_subsyndrome_step pcode M e S he (fun _ _ => False) S' hcl.sub
        (closed_primal hcl)).2.1 h₀).1

/-- In a cleaned step, a restriction that is closed in each two-hop pool is closed under the
multiscale connectivity relation with an empty coarse relation. -/
private theorem closed_dual {pcode : CSSCode3D Q M_Z M_X} {M : ℕ}
    {S S' : BDLStepXMZ pcode M → ZMod 2} {c₀ : M_Z → ZMod 2}
    (h : IsClosedRestriction (fun z a => a ∈ fineTwoHopPool pcode M {z}) S S')
    (u v : BDLStepXMZ pcode M) (hu : S' u ≠ 0)
    (huv : DualMultiscaleConn pcode M (fun _ _ => False) c₀ S u v) : S' v ≠ 0 := by
  induction huv with
  | refl => exact hu
  | tail _ hbc ih =>
    rcases hbc with ⟨_, hc, ⟨_, _, z, hb, hc'⟩ | ⟨_, _, _, _, hF, _⟩⟩
    · exact h.closed z _ _ hb hc' ih hc
    · exact hF.elim

open Classical in
/-- The cleaned step. The coarse syndrome is what the two-stage cleaner leaves, and it has at most
`16/27` times as many violated checks as the fine syndrome. -/
theorem isStep_cleaned [K : LocalCleaners] (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter fun q' : Q =>
        pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0).card ≤ 2)
    (hq_z : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode) :
    IsStep (fun z a => a ∈ fineTwoHopPool pcode M {z}) (rxCleanedCoarseSyndrome pcode M)
      (fun S => ∃ e, syndrome (dualCode pcode) e = S)
      (fun S => ∃ e, syndrome (dualCode (bdlCylinderStepX pcode M)) e = S) 27 16 where
  coarse_mem := by
    rintro S ⟨e, rfl⟩
    exact ⟨rxCleanedCoarseProj pcode M e,
      (rxCleanedCoarseProj_syndrome_eq pcode M hov hq_z h_conn e).1⟩
  weight_le := by
    rintro S ⟨e, he⟩
    have h := dual_subsyndrome_step pcode M hov hq_z h_conn e S he (fun _ _ => False) S
      (fun _ h => h) (closed_dual (.refl _ S))
    exact (isDualCylinderClusterStep_realizable_and_weight pcode M hov hq_z h_conn h.2.1
      ⟨rxCleanedCoarseProj pcode M e, by
        rw [(rxCleanedCoarseProj_syndrome_eq pcode M hov hq_z h_conn e).1, he]⟩).2
  coarse_ne_zero_iff := by
    rintro S S' ⟨e, he⟩ hcl z
    exact (dual_subsyndrome_step pcode M hov hq_z h_conn e S he (fun _ _ => False) S' hcl.sub
      (closed_dual hcl)).1 z
  mem_of_coarse_mem := by
    rintro S S' ⟨e, he⟩ hcl h₀
    exact (isDualCylinderClusterStep_realizable_and_weight pcode M hov hq_z h_conn
      (dual_subsyndrome_step pcode M hov hq_z h_conn e S he (fun _ _ => False) S' hcl.sub
        (closed_dual hcl)).2.1 h₀).1

open Classical in
/-- The coarse syndrome of a parity step, placed at the origins of the cylinders, is obtained from
the fine one by moving each violated check to the origin of its cylinder. -/
theorem embed_coarsePrimalSyndrome (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S : BDLStepXMX pcode M → ZMod 2) :
    embedCoarseStepXMX pcode M (coarsePrimalSyndrome pcode M S) =
      ∑ a, if S a ≠ 0 then singleQubit (Sum.inl (stepXMXOwnerX pcode M a, 0)) else 0 := by
  have h_one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have h_term : ∀ a b : BDLStepXMX pcode M,
      (if S a ≠ 0 then singleQubit (Sum.inl (stepXMXOwnerX pcode M a, 0)) else 0 :
        BDLStepXMX pcode M → ZMod 2) b =
        if b = Sum.inl (stepXMXOwnerX pcode M a, 0) then S a else 0 := by
    intro a b
    by_cases ha : S a = 0
    · simp [ha]
    · simp [singleQubit, h_one _ ha]
  funext b
  rw [Finset.sum_apply, Finset.sum_congr rfl fun a _ => h_term a b]
  rcases b with ⟨x, i⟩ | b
  · by_cases hi : i = 0
    · subst hi
      change ∑ a ∈ Finset.univ.filter (fun a => stepXMXOwnerX pcode M a = x), S a = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [eq_comm]
    · have h₀ : embedCoarseStepXMX pcode M (coarsePrimalSyndrome pcode M S) (Sum.inl (x, i)) =
          0 := by
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
      rw [h₀]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [hi]
  · symm
    exact Finset.sum_eq_zero fun a _ => by simp

open Classical in
/-- Correctness of the recovery in a parity step: join each violated check to the origin of its
cylinder, and lift a coarse chain with the coarse syndrome. -/
theorem syndrome_parity_recover (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    {S : BDLStepXMX pcode M → ZMod 2} {path : BDLStepXMX pcode M → BDLStepXQ pcode M → ZMod 2}
    (h_path : ∀ a, S a ≠ 0 → syndrome (bdlCylinderStepX pcode M) (path a) =
      singleQubit a + singleQubit (Sum.inl (stepXMXOwnerX pcode M a, 0)))
    {e₀ : Q → ZMod 2} (he₀ : syndrome pcode e₀ = coarsePrimalSyndrome pcode M S) :
    syndrome (bdlCylinderStepX pcode M)
      ((∑ a, if S a ≠ 0 then path a else 0) + liftCylinderLZ pcode M e₀) = S := by
  refine syndrome_add_liftCylinderLZ_eq pcode M S _ (coarsePrimalSyndrome pcode M S) e₀ ?_ he₀
  have h_one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have hS : S = ∑ a, if S a ≠ 0 then singleQubit a else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · by_cases hb : S b = 0
      · simp [hb]
      · simp [singleQubit, h_one _ hb]
    · intro a _ hab
      by_cases ha : S a = 0
      · simp [ha]
      · simp [ha, singleQubit, hab.symm]
    · exact fun h => absurd (Finset.mem_univ b) h
  rw [embed_coarsePrimalSyndrome, map_sum]
  refine (congrArg₂ HAdd.hAdd hS rfl).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : S a = 0
  · simp [ha]
  · simp only [ne_eq, ha, not_false_eq_true, ite_true, h_path a ha]
    funext b
    simp only [Pi.add_apply]
    rw [← add_assoc, zmod2_add_self, zero_add]

end Steps

end SharedBath.TowerStep
