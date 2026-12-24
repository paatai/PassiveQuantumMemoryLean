import SharedBath.Tower
import SharedBath.TowerLocalGeometry

/-!
# Locality of the recovery chain of the cluster hierarchy

Let two chains differ only in a ball of radius `r`. Their recovery chains can differ far away from
this ball only when some check near it is violated at a high level of the hierarchy. The theorem
`exists_memoryTower_localAt` makes this precise. It gives constants `C₀` and `C₁` such that, for
each number `n` of welding steps and each ball, there are at most `C₀` vertices of the hierarchy
with the following property. If none of them is violated, then the recovery chains differ only in
the concentric ball of radius `C₁ Λⁿ`. The vertices are checks `n` welding steps below the top
level. Welding steps alternate between parity steps and cleaned steps, so each of these vertices
`v` satisfies `n ≤ 2 gen v + 1`.

The proof is an induction on `n`. For `n = 0`, the vertices are the checks of the top level near
the ball. If none of them is violated, then the two syndromes are equal. In the induction step, a
welding step maps chains that differ only in a ball of radius `r` to coarse chains that differ
only in a ball of radius `r / Λ + 7003`. This is at most `r`, so the same radius can be used at
all levels. The recovery chain of the fine code is the lift of the recovery chain of the coarse
code, up to a correction near the ball.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace TowerLocal

/-- Locality of the recovery chain, as in `Tower.LocalAt`, with an arbitrary condition `P` on the
numbers `gen v` of the vertices near the ball. -/
def LocalGen {B : BundledCSSCode3D} (T : Tower B) (r r' : ℝ) (C₀ : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x0 : Point3D, ∃ Near : Finset T.V, Near.card ≤ C₀ ∧ (∀ v ∈ Near, P (T.gen v)) ∧
    ∀ e e' : B.Q → ZMod 2, (∀ q, e q ≠ e' q → B.code.posQ q ∈ ball3D x0 r) →
      Disjoint Near (T.act (syndrome B.code e)) → Disjoint Near (T.act (syndrome B.code e')) →
      ∀ q, T.recover (syndrome B.code e) q ≠ T.recover (syndrome B.code e') q →
        B.code.posQ q ∈ ball3D x0 r'

/-- Locality for larger radii of the recovery chains and weaker conditions on `gen`. -/
lemma LocalGen.mono {B : BundledCSSCode3D} {T : Tower B} {r r₁ r₂ : ℝ} {C₀ : ℕ} {P P' : ℕ → Prop}
    (h : LocalGen T r r₁ C₀ P) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hP : ∀ g, P g → P' g) :
    LocalGen T r r₂ C₀ P' := by
  intro x0
  obtain ⟨Near, hcard, hgen, hloc⟩ := h x0
  exact ⟨Near, hcard, fun v hv => hP _ (hgen v hv), fun e e' he hd hd' q hq =>
    ball3D_mono x0 hr₁ hr (hloc e e' he hd hd' q hq)⟩

/-! ### The top level -/

/-- A bound for the number of checks within `r + 8` of a point. -/
def count (r : ℝ) : ℕ := ⌊bdlDensityT⌋₊ * (2 * ⌈r + 9⌉₊ + 1) ^ 3

/-- Locality at the top level: if no check of the top level near the ball is violated, then the two
recovery chains are equal. -/
lemma base_local {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) (T : Tower B)
    (hact : ∀ S x, S x ≠ 0 → T.top x ∈ T.act S) (hgen : ∀ x, T.gen (T.top x) = 0)
    {r : ℝ} (hr : 0 ≤ r) {P : ℕ → Prop} (hP : P 0) : LocalGen T r 0 (count r) P := by
  classical
  intro x0
  refine ⟨(Finset.univ.filter fun x => B.code.posX x ∈ ball3D x0 (r + 8)).image T.top, ?_, ?_, ?_⟩
  · refine le_trans Finset.card_image_le ?_
    refine le_trans (le_of_eq ?_) (card_filter_mem_ball3D_le B.code.posX (T := ⌊bdlDensityT⌋₊)
      (fun x1 => Nat.le_floor (hB.2.2.1 x1).2.2) x0 (R := r + 8) (N := ⌈r + 9⌉₊) (by linarith)
      (by linarith [Nat.le_ceil (r + 9)]))
    congr!
  · intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    rw [hgen]
    exact hP
  · intro e e' he hd hd' q hq
    refine (hq ?_).elim
    have hzero : ∀ e₁ : B.Q → ZMod 2, Disjoint ((Finset.univ.filter fun x =>
        B.code.posX x ∈ ball3D x0 (r + 8)).image T.top) (T.act (syndrome B.code e₁)) →
        ∀ x, B.code.posX x ∈ ball3D x0 (r + 8) → syndrome B.code e₁ x = 0 := by
      intro e₁ h₁ x hx
      by_contra hne
      exact Finset.disjoint_left.mp h₁
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)) (hact _ x hne)
    have hS : syndrome B.code e = syndrome B.code e' := by
      funext x
      by_contra hne
      have hx := syndrome_local B.code (by norm_num) hB.2.1.2 hr he hne
      exact hne ((hzero e hd x hx).trans (hzero e' hd' x hx).symm)
    rw [hS]

/-! ### Rescaling -/

/-- The coarse edges of the rescaled and shifted code have length at most `2001 Λ`. -/
lemma coarseEdgeBound {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) :
    HasCoarseEdgeBound (bdlPerturbedOfBundled B) (2001 * (bdlLambda : ℝ)) := by
  have h := hasCoarseEdgeBound_of_validLLLPerturbation B
    (validLLLSphericalCapPerturbation_of_invariants B hB)
  have h1 : 2 * bdlAlpha + 1 = 2001 := by norm_num [bdlAlpha, bdlAlphaNat]
  rw [h1] at h
  exact h

/-- The shift of a qubit has length at most `1000 Λ`. -/
lemma shift_le {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) (q : B.Q) :
    distSq3D ((bdlLLLPerturbation B).1 q) (fun _ => 0) ≤ (1000 * (bdlLambda : ℝ)) ^ 2 := by
  refine le_of_eq (((validLLLSphericalCapPerturbation_of_invariants B hB).1 q).trans ?_)
  have h1 : bdlAlpha = 1000 := by norm_num [bdlAlpha, bdlAlphaNat]
  rw [bdlCapRadius, h1]

/-- A qubit with its rescaled position in a ball of radius `r` has its original position in a ball
of radius `r / Λ + 1000`. -/
lemma posQ_mem_coarse {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) {x0 : Point3D} {r : ℝ}
    (hr : 0 ≤ r) {q : B.Q} (h : (bdlPerturbedOfBundled B).posQ q ∈ ball3D x0 r) :
    B.code.posQ q ∈ ball3D (fun a => x0 a / (bdlLambda : ℝ)) (r / (bdlLambda : ℝ) + 1000) :=
  perturb_point_mem_coarse_ball x0 (B.code.posQ q) ((bdlLLLPerturbation B).1 q) bdlLambda
    bdlLambda_pos hr (by norm_num) (shift_le hB q) h

/-- A qubit with its original position in a ball of radius `ρ` has its rescaled position in a ball
of radius `Λ (ρ + 1000)`. -/
lemma posQ_mem_fine {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) {x0 : Point3D} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {q : B.Q}
    (h : B.code.posQ q ∈ ball3D (fun a => x0 a / (bdlLambda : ℝ)) ρ) :
    (bdlPerturbedOfBundled B).posQ q ∈ ball3D x0 ((bdlLambda : ℝ) * (ρ + 1000)) :=
  coarse_ball_mem_perturb_point x0 (B.code.posQ q) ((bdlLLLPerturbation B).1 q) bdlLambda
    bdlLambda_pos hρ (by norm_num) (shift_le hB q) h

/-- For `r ≥ 7005`, the radius `r / Λ + 7003` of the coarse ball is at most `r`. -/
lemma div_lambda_add_le {r : ℝ} (hr : 7005 ≤ r) : r / (bdlLambda : ℝ) + 7003 ≤ r := by
  have hL : (10000 : ℝ) ≤ bdlLambda := bdlLambda_ge_10000
  have h1 : r / (bdlLambda : ℝ) ≤ r / 10000 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hL
  linarith

/-! ### One welding step -/

/-- Locality passes from a coarse tower `T` to a fine tower `T'` when the violated checks and the
recovery chains of the two towers are compatible with a local projection `proj` of the chains. Here
`coarse` is the corresponding map of the syndromes, and `c x0` is the centre of the coarse ball. -/
lemma LocalGen.step {B B' : BundledCSSCode3D} {T : Tower B} {T' : Tower B'} {r ρ ρ' : ℝ} {C₀ : ℕ}
    {P P' : ℕ → Prop} (hT : LocalGen T r ρ C₀ P) (hr : 0 ≤ r) (c : Point3D → Point3D)
    (ι : T.V ↪ T'.V) (proj : (B'.Q → ZMod 2) → B.Q → ZMod 2)
    (coarse : (B'.M_X → ZMod 2) → B.M_X → ZMod 2)
    (hcoarse : ∀ e, coarse (syndrome B'.code e) = syndrome B.code (proj e))
    (hrange : ∀ a q, B'.code.checkX a q ≠ 0 →
      distSq3D (B'.code.posQ q) (B'.code.posX a) ≤ 8 ^ 2)
    (hgen : ∀ v, P (T.gen v) → P' (T'.gen (ι v)))
    (hact : ∀ S v, v ∈ T.act (coarse S) → ι v ∈ T'.act S)
    (hproj : ∀ x0 e e', (∀ q, e q ≠ e' q → B'.code.posQ q ∈ ball3D x0 r) →
      ∀ q, proj e q ≠ proj e' q → B.code.posQ q ∈ ball3D (c x0) r)
    (hrec : ∀ x0 S S', (∀ a, S a ≠ S' a → B'.code.posX a ∈ ball3D x0 (r + 8)) →
      (∀ q, T.recover (coarse S) q ≠ T.recover (coarse S') q → B.code.posQ q ∈ ball3D (c x0) ρ) →
      ∀ q, T'.recover S q ≠ T'.recover S' q → B'.code.posQ q ∈ ball3D x0 ρ') :
    LocalGen T' r ρ' C₀ P' := by
  intro x0
  obtain ⟨Near, hcard, hP, hloc⟩ := hT (c x0)
  have hdisj : ∀ e, Disjoint (Near.map ι) (T'.act (syndrome B'.code e)) →
      Disjoint Near (T.act (syndrome B.code (proj e))) := by
    intro e h
    rw [← hcoarse, Finset.disjoint_left]
    exact fun v hv hv' =>
      Finset.disjoint_left.mp h (Finset.mem_map_of_mem ι hv) (hact _ v hv')
  refine ⟨Near.map ι, (Finset.card_map ι).trans_le hcard, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact hgen u (hP u hu)
  · intro e e' he hd hd'
    have h := hloc (proj e) (proj e') (hproj x0 e e' he) (hdisj e hd) (hdisj e' hd')
    rw [← hcoarse, ← hcoarse] at h
    exact hrec x0 _ _ (fun a => syndrome_local B'.code (by norm_num) hrange hr he) h

/-- The violated checks of the coarse tower are violated checks of the extended tower. -/
lemma inl_mem_extend {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {C : Finset V} (c : W → ZMod 2) {v : V} (hv : v ∈ C) :
    Sum.inl v ∈ extendHierClusterSupport C c := by
  simp [extendHierClusterSupport, hv]

/-- The violated fine checks are violated checks of the extended tower. -/
lemma inr_mem_extend {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (C : Finset V) {c : W → ZMod 2} {x : W} (hx : c x ≠ 0) :
    Sum.inr x ∈ extendHierClusterSupport C c := by
  simp [extendHierClusterSupport, hx]

/-- The support of a fiber path lies in the cylinder of its check. -/
lemma fiberPath_support (B : BundledCSSCode3D) (a : FineX B) (q : FineQ B)
    (hq : Tower.fiberPath B a q ≠ 0) :
    ∃ qX : BDLCX1 (bdlPerturbedOfBundled B) bdlSubdivPred, q = Sum.inl qX ∧
      cX1OwnerX (bdlPerturbedOfBundled B) bdlSubdivPred qX =
        stepXMXOwnerX (bdlPerturbedOfBundled B) bdlSubdivPred a := by
  unfold Tower.fiberPath at hq
  split_ifs at hq with h
  · exact h.choose_spec.1 q hq
  · exact (hq rfl).elim

open scoped Classical in
/-- The correction in the parity step is local: if two syndromes differ only in a ball of radius
`r`, then the sums of the fiber paths differ only in the ball of radius `r + 8004 Λ`. -/
lemma fiberSum_local {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) {x0 : Point3D} {r : ℝ}
    (hr : 0 ≤ r) {S S' : FineX B → ZMod 2}
    (hS : ∀ a, S a ≠ S' a →
      (bdlCylinderStepX (bdlPerturbedOfBundled B) bdlSubdivPred).posX a ∈ ball3D x0 r)
    {q : FineQ B} (hq : (∑ a : FineX B, if S a ≠ 0 then Tower.fiberPath B a else 0) q ≠
      (∑ a : FineX B, if S' a ≠ 0 then Tower.fiberPath B a else 0) q) :
    (bdlCylinderStepX (bdlPerturbedOfBundled B) bdlSubdivPred).posQ q ∈
      ball3D x0 (r + 8004 * (bdlLambda : ℝ)) := by
  have hD := coarseEdgeBound hB
  rw [Finset.sum_apply, Finset.sum_apply] at hq
  obtain ⟨a, ha⟩ : ∃ a : FineX B, (if S a ≠ 0 then Tower.fiberPath B a else 0) q ≠
      (if S' a ≠ 0 then Tower.fiberPath B a else 0) q := by
    by_contra h
    push Not at h
    exact hq (Finset.sum_congr rfl fun a _ => h a)
  have h1 : S a ≠ S' a := fun h => ha (by rw [h])
  have h2 : Tower.fiberPath B a q ≠ 0 := by
    intro h
    apply ha
    split_ifs <;> simp [h]
  obtain ⟨qX, rfl, hqX⟩ := fiberPath_support B a q h2
  have h3 := ownerX_mem_of_posX_mem hD hr (hS a h1)
  rw [← hqX] at h3
  have h4 := posQ_inl_mem_of_ownerX_mem hD (by positivity) h3
  have h5 : r + 2 * (2001 * (bdlLambda : ℝ)) + 2 * (2001 * (bdlLambda : ℝ)) =
      r + 8004 * (bdlLambda : ℝ) := by ring
  rwa [h5] at h4

/-- If two sums of functions differ at a point, then the first or the second summands differ. -/
lemma ne_or_ne_of_add_ne {α : Type} {u u' w w' : α → ZMod 2} {q : α}
    (h : (u + w) q ≠ (u' + w') q) : u q ≠ u' q ∨ w q ≠ w' q := by
  by_contra hc
  push Not at hc
  exact h (by rw [Pi.add_apply, Pi.add_apply, hc.1, hc.2])

open scoped Classical in
/-- Locality passes from a tower to the tower of the parity step. -/
lemma parity_local {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) {T : Tower B} {r ρ : ℝ}
    {C₀ : ℕ} {P : ℕ → Prop} (hr : 7005 ≤ r) (hρ : 0 ≤ ρ) (hT : LocalGen T r ρ C₀ P) :
    LocalGen (Tower.parity T) r ((bdlLambda : ℝ) * ρ + (r + 13000) * (bdlLambda : ℝ)) C₀ P := by
  have hL : (10000 : ℝ) ≤ bdlLambda := bdlLambda_ge_10000
  have hD := coarseEdgeBound hB
  refine hT.step (by linarith) (fun x0 a => x0 a / (bdlLambda : ℝ)) ⟨Sum.inl, Sum.inl_injective⟩
    (projCylinderLZ (bdlPerturbedOfBundled B) bdlSubdivPred)
    (coarsePrimalSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred)
    (coarseSyndromeStepXMX_syndrome_eq (bdlPerturbedOfBundled B) bdlSubdivPred)
    (hasBDLConeInvariants_bdlRandomStepX B hB).2.1.2 (fun _ h => h)
    (fun S v hv => inl_mem_extend _ hv) ?_ ?_
  · intro x0 e e' he q hq
    have h1 := posQ_mem_coarse hB (by positivity)
      (projCylinderLZ_diff_in_ball (bdlPerturbedOfBundled B) bdlSubdivPred hD x0
        (by linarith) e e' he q hq)
    have h2 : (r + 2001 * (bdlLambda : ℝ)) / (bdlLambda : ℝ) = r / (bdlLambda : ℝ) + 2001 := by
      field_simp
    refine ball3D_mono _ (by positivity) ?_ h1
    linarith [div_lambda_add_le hr]
  · intro x0 S S' hS hrec q hq
    rcases ne_or_ne_of_add_ne hq with h | h
    · refine ball3D_mono x0 (by positivity) ?_ (fiberSum_local hB (by linarith) hS h)
      nlinarith
    · refine ball3D_mono x0 (by positivity) ?_ (liftCylinderLZ_local hD (by positivity)
        (fun q0 hq0 => posQ_mem_fine hB hρ (hrec q0 hq0)) h)
      nlinarith

open scoped Classical in
/-- Locality passes from a tower to the tower of the cleaned step. This step increases `gen` by one
for the vertices of the coarse tower. -/
lemma cleaned_local [K : LocalCleaners] {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B)
    {T : Tower (dualBundled B)} {r ρ : ℝ} {C₀ : ℕ} {P P' : ℕ → Prop} (hr : 7005 ≤ r) (hρ : 0 ≤ ρ)
    (hP : ∀ g, P g → P' (g + 1)) (hT : LocalGen T r ρ C₀ P) :
    LocalGen (Tower.cleaned T) r ((bdlLambda : ℝ) * ρ + (r + 13000) * (bdlLambda : ℝ)) C₀ P' := by
  have hL : (10000 : ℝ) ≤ bdlLambda := bdlLambda_ge_10000
  have hD := coarseEdgeBound hB
  have hrange := (hasBDLConeInvariants_bdlRandomStepX B hB).2.1.1
  refine hT.step (by linarith) (fun x0 a => x0 a / (bdlLambda : ℝ)) ⟨Sum.inl, Sum.inl_injective⟩
    (rxCleanedCoarseProj (bdlPerturbedOfBundled B) bdlSubdivPred)
    (rxCleanedCoarseSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred)
    (fun e => (rxCleanedCoarseProj_syndrome_eq (bdlPerturbedOfBundled B) bdlSubdivPred
      hB.1.2 hB.2.2.2.1.2 hB.2.2.2.2.1 e).1.symm)
    hrange (fun v h => hP _ h) (fun S v hv => inl_mem_extend _ hv) ?_ ?_
  · intro x0 e e' he q hq
    have h1 := posQ_mem_coarse hB (by positivity)
      (rxCleanedCoarseProj_diff_in_ball (bdlPerturbedOfBundled B) bdlSubdivPred hD x0
        (by linarith) e e' he q hq)
    have h2 : (r + 3 * (2001 * (bdlLambda : ℝ))) / (bdlLambda : ℝ) =
        r / (bdlLambda : ℝ) + 6003 := by
      field_simp
      ring
    refine ball3D_mono _ (by positivity) ?_ h1
    linarith [div_lambda_add_le hr]
  · intro x0 S S' hS hrec q hq
    rcases ne_or_ne_of_add_ne hq with h | h
    · refine ball3D_mono x0 (by positivity) ?_ (cleanTwoStageRX_local hD
        (by norm_num : (0 : ℝ) ≤ 8) hrange (by linarith) hS h)
      nlinarith
    · refine ball3D_mono x0 (by positivity) ?_ (liftCylinderLX_local hD (by positivity)
        (fun q0 hq0 => posQ_mem_fine hB hρ (hrec q0 hq0)) h)
      nlinarith

/-! ### All welding steps -/

/-- The radius in which the recovery chains can differ after `n` welding steps. -/
def radius (r : ℝ) (n : ℕ) : ℝ := 2 * (r + 13000) * ((bdlLambda : ℝ) ^ n - 1)

/-- The radii are nonnegative. -/
lemma radius_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ radius r n := by
  have hL : (10000 : ℝ) ≤ bdlLambda := bdlLambda_ge_10000
  have h1 : 1 ≤ (bdlLambda : ℝ) ^ n := one_le_pow₀ (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

/-- The recursion for the radii, from the bounds for one welding step. -/
lemma radius_succ {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (bdlLambda : ℝ) * radius r n + (r + 13000) * (bdlLambda : ℝ) ≤ radius r (n + 1) := by
  have hL : (10000 : ℝ) ≤ bdlLambda := bdlLambda_ge_10000
  unfold radius
  rw [pow_succ]
  nlinarith

open scoped Classical in
/-- If a tower is local for all depths `n ≤ N`, then the tower of the parity step is local for all
depths `n ≤ N + 1`. -/
lemma parity_all {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) {T : Tower B} {r : ℝ} {N : ℕ}
    (hr : 7005 ≤ r)
    (h : ∀ n ≤ N, LocalGen T r (radius r n) (count r) fun g => n ≤ 2 * g) :
    ∀ n ≤ N + 1, LocalGen (Tower.parity T) r (radius r n) (count r) fun g => n ≤ 2 * g + 1 := by
  have hr0 : 0 ≤ r := by linarith
  intro n hn
  rcases n with _ | m
  · exact (base_local (hasBDLConeInvariants_bdlRandomStepX B hB) (Tower.parity T)
      (fun S x hx => inr_mem_extend _ hx) (fun _ => rfl) hr0 (P := fun _ => True) trivial).mono
      le_rfl (radius_nonneg hr0 0) fun _ _ => Nat.zero_le _
  · have hL : (0 : ℝ) ≤ bdlLambda := Nat.cast_nonneg _
    exact (parity_local hB hr (radius_nonneg hr0 m) (h m (by omega))).mono
      (add_nonneg (mul_nonneg hL (radius_nonneg hr0 m)) (mul_nonneg (by linarith) hL))
      (radius_succ hr0 m) fun g hg => by omega

open scoped Classical in
/-- If a tower is local for all depths `n ≤ N`, then the tower of the cleaned step is local for all
depths `n ≤ N + 1`. -/
lemma cleaned_all [K : LocalCleaners] {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B)
    {T : Tower (dualBundled B)}
    {r : ℝ} {N : ℕ} (hr : 7005 ≤ r)
    (h : ∀ n ≤ N, LocalGen T r (radius r n) (count r) fun g => n ≤ 2 * g + 1) :
    ∀ n ≤ N + 1, LocalGen (Tower.cleaned T) r (radius r n) (count r) fun g => n ≤ 2 * g := by
  have hr0 : 0 ≤ r := by linarith
  intro n hn
  rcases n with _ | m
  · exact (base_local (hasBDLConeInvariants_dualBundled _
      (hasBDLConeInvariants_bdlRandomStepX B hB)) (Tower.cleaned T)
      (fun S x hx => inr_mem_extend _ hx) (fun _ => rfl) hr0 (P := fun _ => True) trivial).mono
      le_rfl (radius_nonneg hr0 0) fun _ _ => Nat.zero_le _
  · have hL : (0 : ℝ) ≤ bdlLambda := Nat.cast_nonneg _
    exact (cleaned_local hB hr (radius_nonneg hr0 m) (P' := fun g => m + 1 ≤ 2 * g)
      (fun g hg => by omega) (h m (by omega))).mono
      (add_nonneg (mul_nonneg hL (radius_nonneg hr0 m)) (mul_nonneg (by linarith) hL))
      (radius_succ hr0 m) fun g hg => hg

/-- Locality of the one-level tower, for the depth `0`. -/
lemma base_all {B : BundledCSSCode3D} (hB : HasBDLConeInvariants B) {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hn : n = 0) (P : ℕ → Prop) (hP : P 0) :
    LocalGen (Tower.base B) r (radius r n) (count r) P := by
  subst hn
  have hact : ∀ (S : B.M_X → ZMod 2) x, S x ≠ 0 →
      (Tower.base B).top x ∈ (Tower.base B).act S := by
    intro S x hx
    change x ∈ Finset.univ.filter fun x => S x ≠ 0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  exact (base_local hB (Tower.base B) hact (fun _ => rfl) hr hP).mono le_rfl
    (radius_nonneg hr 0) fun _ h => h

/-- Locality of the towers over the `X`-checks, for all depths. -/
lemma towerX_local [K : LocalCleaners] {r : ℝ} (hr : 7005 ≤ r) (j : ℕ) :
    ∀ n ≤ 2 * j, LocalGen (towerX j) r (radius r n) (count r) fun g => n ≤ 2 * g := by
  induction j with
  | zero =>
    exact fun n hn => base_all (hasBDLConeInvariants_bdlIteratedBundled 0) (by linarith)
      (by omega) _ (by omega)
  | succ j ih =>
    have hB := hasBDLConeInvariants_bdlIteratedBundled j
    exact cleaned_all (hasBDLConeInvariants_dualBundled _
      (hasBDLConeInvariants_bdlRandomStepX _ hB)) hr (parity_all hB hr ih)

/-- Locality of the towers over the `Z`-checks, for all depths. -/
lemma towerZ_local [K : LocalCleaners] {r : ℝ} (hr : 7005 ≤ r) (j : ℕ) :
    ∀ n ≤ 2 * j, LocalGen (towerZ j) r (radius r n) (count r) fun g => n ≤ 2 * g + 1 := by
  induction j with
  | zero =>
    exact fun n hn => base_all (hasBDLConeInvariants_dualBundled _
      (hasBDLConeInvariants_bdlIteratedBundled 0)) (by linarith) (by omega) _ (by omega)
  | succ j ih =>
    have hB := hasBDLConeInvariants_bdlIteratedBundled j
    exact parity_all (hasBDLConeInvariants_dualBundled _
      (hasBDLConeInvariants_bdlRandomStepX _ hB)) hr (cleaned_all hB hr ih)

/-- `LocalGen` with the condition of `Tower.LocalAt` gives `Tower.LocalAt`, for a smaller radius of
the change and a larger radius of the recovery chains. -/
lemma LocalGen.localAt {B : BundledCSSCode3D} {T : Tower B} {r r₁ ρ ρ' : ℝ} {C₀ n : ℕ}
    (h : LocalGen T r₁ ρ C₀ fun g => n ≤ 2 * g + 1) (hr : r ^ 2 ≤ r₁ ^ 2) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ ρ') : T.LocalAt r ρ' C₀ n := by
  intro x0
  obtain ⟨Near, hcard, hgen, hloc⟩ := h x0
  exact ⟨Near, hcard, hgen, fun e e' he hd hd' q hq => ball3D_mono x0 hρ hρ'
    (hloc e e' (fun q hq => le_trans (he q hq) hr) hd hd' q hq)⟩

/-- Transport of the locality along an equality of codes, for the `X`-checks. -/
lemma localAt_castX {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂) {T : Tower B₁} {r r' : ℝ} {C₀ n : ℕ}
    (hT : T.LocalAt r r' C₀ n) : (Tower.castX h T).LocalAt r r' C₀ n := by
  subst h
  exact hT

/-- Transport of the locality along an equality of codes, for the `Z`-checks. -/
lemma localAt_castZ {B₁ B₂ : BundledCSSCode3D} (h : B₁ = B₂) {T : Tower (dualBundled B₁)}
    {r r' : ℝ} {C₀ n : ℕ} (hT : T.LocalAt r r' C₀ n) : (Tower.castZ h T).LocalAt r r' C₀ n := by
  subst h
  exact hT

end TowerLocal

/-- Locality of the recovery chains of the memory, with constants that do not depend on its size. A
change of a chain in a ball of radius `r` changes the recovery chain only in the concentric ball of
radius `C₁ Λⁿ`, unless one of at most `C₀` vertices `v` with `gen v ≥ (n - 1) / 2` is violated. -/
theorem exists_memoryTower_localAt [K : LocalCleaners] (r : ℝ) :
    ∃ (C₀ : ℕ) (C₁ : ℝ), ∀ k n, n ≤ 2 * k + 2 →
    (memoryTowerX k).LocalAt r (C₁ * (bdlLambda : ℝ) ^ n) C₀ n ∧
      (memoryTowerZ k).LocalAt r (C₁ * (bdlLambda : ℝ) ^ n) C₀ n := by
  have hr₁ : (7005 : ℝ) ≤ max |r| 7005 := le_max_right _ _
  have hr₀ : (0 : ℝ) ≤ max |r| 7005 := by linarith
  have hrr : r ^ 2 ≤ max |r| 7005 ^ 2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) (le_max_left _ _) 2
  refine ⟨TowerLocal.count (max |r| 7005), 2 * (max |r| 7005 + 13000), fun k n hn => ?_⟩
  have hρ : TowerLocal.radius (max |r| 7005) n ≤
      2 * (max |r| 7005 + 13000) * (bdlLambda : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  constructor
  · exact TowerLocal.localAt_castX _ (((TowerLocal.towerX_local hr₁ (k + 1) n (by omega)).mono
      (TowerLocal.radius_nonneg hr₀ n) le_rfl fun g hg => by omega).localAt hrr
      (TowerLocal.radius_nonneg hr₀ n) hρ)
  · exact TowerLocal.localAt_castZ _ ((TowerLocal.towerZ_local hr₁ (k + 1) n (by omega)).localAt hrr
      (TowerLocal.radius_nonneg hr₀ n) hρ)

end SharedBath
