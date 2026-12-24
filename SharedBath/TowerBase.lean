import SharedBath.Memory
import SharedBath.Tower

/-!
# The bottom level of the cluster hierarchy

The memory at level `2k+2` is obtained from the surface-code seed by `k+1` pairs of welding steps.
The decoded parity of a chain `e` is the value of the recursive parity rule at the syndrome of `e`,
plus the pairing of `e` with the bare logical chain. This file shows that a change of the chain in a
ball of radius `Λ ^ (2k)` changes the decoded parity only if one of the two syndromes has a violated
check at the bottom of the hierarchy.

* For the `X`-checks the bottom level consists of the `X`-checks of the code after the first pair of
  welding steps, see `baseX`.
* For the `Z`-checks the bottom level consists of the `Z`-checks of the code after the first welding
  step, see `baseZ`.

In both cases the number of these checks does not depend on `k`, and there are `k` cleaned steps
between them and the top level. A bottom check is violated exactly if the syndrome that is pushed
down through the hierarchy does not vanish there. The statement about the decoded parity then
follows from the immunity of the parity rules, `primal_pushedSyndrome_ne_zero_of_ball_discrepancy`
and `dual_pushedSyndrome_ne_zero_of_ball_discrepancy`.

The main results are `exists_baseX` and `exists_baseZ`.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace TowerBase

/-! ## The coarse vertices of a tower -/

section Extend

variable {V M : Type} [Fintype V] [DecidableEq V] {_ : Fintype M} {_ : DecidableEq M}

/-- The coarse vertices of the extended set are those of the given set. -/
theorem inl_mem_extend {C : Finset V} {c : M → ZMod 2} {v : V} :
    Sum.inl v ∈ extendHierClusterSupport C c ↔ v ∈ C := by
  simp [extendHierClusterSupport]

/-- The fine vertices of the extended set are the violated fine checks. -/
theorem inr_mem_extend {C : Finset V} {c : M → ZMod 2} {a : M} :
    Sum.inr a ∈ extendHierClusterSupport C c ↔ c a ≠ 0 := by
  simp [extendHierClusterSupport]

end Extend

/-- The vertices of `T` as coarse vertices of `Tower.parity T`. -/
def inParity {B : BundledCSSCode3D} (T : Tower B) (v : T.V) : (Tower.parity T).V :=
  (Sum.inl v : T.V ⊕ FineX B)

/-- A coarse vertex is violated in `Tower.parity T` exactly if it is violated in `T` for the parity
of the violated fine checks in each cylinder. -/
theorem inParity_mem_act {B : BundledCSSCode3D} (T : Tower B)
    (S : (bdlRandomStepX B).M_X → ZMod 2) (v : T.V) :
    inParity T v ∈ (Tower.parity T).act S ↔
      v ∈ T.act (coarsePrimalSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred S) :=
  inl_mem_extend

/-- The vertices of `T` as coarse vertices of `Tower.cleaned T`. -/
def inCleaned [LocalCleaners] {B : BundledCSSCode3D} (T : Tower (dualBundled B)) (v : T.V) :
    (Tower.cleaned T).V :=
  (Sum.inl v : T.V ⊕ FineZ B)

/-- A coarse vertex is violated in `Tower.cleaned T` exactly if it is violated in `T` for the
syndrome that the cleaner leaves. -/
theorem inCleaned_mem_act [K : LocalCleaners] {B : BundledCSSCode3D} (T : Tower (dualBundled B))
    (S : (dualBundled (bdlRandomStepX B)).M_X → ZMod 2) (v : T.V) :
    inCleaned T v ∈ (Tower.cleaned T).act S ↔
      v ∈ T.act (rxCleanedCoarseSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred S) :=
  inl_mem_extend

/-- A check of the top level is violated in `Tower.cleaned T` exactly if the syndrome does not
vanish there. -/
theorem top_mem_cleaned_act [K : LocalCleaners] {B : BundledCSSCode3D} (T : Tower (dualBundled B))
    (S : (dualBundled (bdlRandomStepX B)).M_X → ZMod 2)
    (x : (dualBundled (bdlRandomStepX B)).M_X) :
    (Tower.cleaned T).top x ∈ (Tower.cleaned T).act S ↔ S x ≠ 0 :=
  inr_mem_extend

/-! ## The bottom level -/

/-- The bottom vertices of `towerX (k + 1)`: the `X`-checks of the code after the first pair of
welding steps. -/
def baseX [K : LocalCleaners] : (k : ℕ) → (bdlIteratedBundled 1).M_X → (towerX (k + 1)).V
  | 0 => (towerX 1).top
  | k + 1 => fun x =>
      inCleaned (B := dualBundled (bdlRandomStepX (bdlIteratedBundled (k + 1))))
        (Tower.parity (towerX (k + 1))) (inParity (towerX (k + 1)) (baseX k x))

/-- There are `k` cleaned steps between the top level and the bottom vertices: a parity step does
not change `gen`, and a cleaned step adds one. -/
theorem gen_baseX [K : LocalCleaners] (k : ℕ) (x : (bdlIteratedBundled 1).M_X) :
    (towerX (k + 1)).gen (baseX k x) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

/-- A bottom vertex is violated exactly if the pushed syndrome does not vanish there. -/
theorem baseX_mem_act [K : LocalCleaners] (k : ℕ) (S : (bdlIteratedBundled (k + 1)).M_X → ZMod 2)
    (x : (bdlIteratedBundled 1).M_X) :
    baseX k x ∈ (towerX (k + 1)).act S ↔ pushedSyndromePrimal k S x ≠ 0 := by
  induction k with
  | zero =>
    exact top_mem_cleaned_act (B := dualBundled (bdlRandomStepX (bdlIteratedBundled 0)))
      (Tower.parity (towerX 0)) S x
  | succ k ih =>
    exact ((inCleaned_mem_act (B := dualBundled (bdlRandomStepX (bdlIteratedBundled (k + 1))))
      (Tower.parity (towerX (k + 1))) S _).trans (inParity_mem_act (towerX (k + 1)) _ _)).trans
        (ih _)

/-- The bottom vertices of `towerZ (k + 1)`: the `Z`-checks of the code after the first welding
step. -/
def baseZ [K : LocalCleaners] :
    (k : ℕ) → (bdlRandomStepX (bdlIteratedBundled 0)).M_Z → (towerZ (k + 1)).V
  | 0 => fun x =>
      inParity (B := dualBundled (bdlRandomStepX (bdlIteratedBundled 0)))
        (Tower.cleaned (B := bdlIteratedBundled 0) (towerZ 0))
        ((Tower.cleaned (B := bdlIteratedBundled 0) (towerZ 0)).top x)
  | k + 1 => fun x =>
      inParity (B := dualBundled (bdlRandomStepX (bdlIteratedBundled (k + 1))))
        (Tower.cleaned (B := bdlIteratedBundled (k + 1)) (towerZ (k + 1)))
        (inCleaned (B := bdlIteratedBundled (k + 1)) (towerZ (k + 1)) (baseZ k x))

/-- There are `k` cleaned steps between the top level and the bottom vertices. -/
theorem gen_baseZ [K : LocalCleaners] (k : ℕ) (x : (bdlRandomStepX (bdlIteratedBundled 0)).M_Z) :
    (towerZ (k + 1)).gen (baseZ k x) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

/-- A bottom vertex is violated exactly if the pushed syndrome does not vanish there. -/
theorem baseZ_mem_act [K : LocalCleaners] (k : ℕ) (S : (bdlIteratedBundled (k + 1)).M_Z → ZMod 2)
    (x : (bdlRandomStepX (bdlIteratedBundled 0)).M_Z) :
    baseZ k x ∈ (towerZ (k + 1)).act S ↔
      pushedSyndromeDualHalf k (coarsePrimalSyndrome
        (bdlPerturbedOfBundled (dualBundled (bdlRandomStepX (bdlIteratedBundled k))))
        bdlSubdivPred S) x ≠ 0 := by
  induction k with
  | zero =>
    exact (inParity_mem_act (B := dualBundled (bdlRandomStepX (bdlIteratedBundled 0)))
      (Tower.cleaned (B := bdlIteratedBundled 0) (towerZ 0)) S _).trans
        (top_mem_cleaned_act (B := bdlIteratedBundled 0) (towerZ 0) _ x)
  | succ k ih =>
    exact ((inParity_mem_act (B := dualBundled (bdlRandomStepX (bdlIteratedBundled (k + 1))))
      (Tower.cleaned (B := bdlIteratedBundled (k + 1)) (towerZ (k + 1))) S _).trans
        (inCleaned_mem_act (B := bdlIteratedBundled (k + 1)) (towerZ (k + 1)) _ _)).trans (ih _)

/-! ## The decoded parity -/

theorem pow_lambda_nonneg (k : ℕ) : 0 ≤ (bdlLambda : ℝ) ^ (2 * k) :=
  pow_nonneg (Nat.cast_nonneg bdlLambda) _

/-- The radius `Λ ^ (2k)` is admissible in the immunity lemmas. -/
theorem scaleDownRadius_pow_le (k : ℕ) :
    scaleDownRadius (2 * k) ((bdlLambda : ℝ) ^ (2 * k)) ≤ 7015 := by
  have hpos : (0 : ℝ) < (bdlLambda : ℝ) ^ (2 * k) := pow_pos (Nat.cast_pos.mpr bdlLambda_pos) _
  have h := scaleDownRadius_bound (2 * k) hpos.le
  rw [div_self hpos.ne'] at h
  linarith

/-- If the image of `f` does not meet the violated vertices, and `f x` is violated exactly if
`p x ≠ 0`, then `p = 0`. -/
theorem eq_zero_of_disjoint_image {V M : Type} [Fintype M] [DecidableEq V] {f : M → V}
    {A : Finset V} {p : M → ZMod 2} (hf : ∀ x, f x ∈ A ↔ p x ≠ 0)
    (h : Disjoint (Finset.univ.image f) A) : p = 0 := by
  funext x
  by_contra hx
  have hmem : f x ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ x)
  exact Finset.disjoint_left.mp h hmem ((hf x).mpr hx)

theorem le_of_mem_image {V M : Type} [Fintype M] [DecidableEq V] {f : M → V} {g : V → ℕ} {k : ℕ}
    (hf : ∀ x, g (f x) = k) : ∀ v ∈ Finset.univ.image f, k ≤ g v := by
  intro v hv
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
  exact (hf x).ge

/-- A change of a chain in a ball of radius `Λ ^ (2k)` does not change the decoded parity of the
`X`-check syndrome if no bottom vertex is violated. -/
theorem parity_eq_of_disjoint_baseX [K : LocalCleaners] (k : ℕ) (x0 : Point3D)
    (e e' : (bdlIteratedBundled (k + 1)).Q → ZMod 2)
    (hball : ∀ q, e q ≠ e' q →
      (bdlIteratedBundled (k + 1)).code.posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k)))
    (hd : Disjoint (Finset.univ.image (baseX k))
      ((towerX (k + 1)).act (syndrome (bdlIteratedBundled (k + 1)).code e)))
    (hd' : Disjoint (Finset.univ.image (baseX k))
      ((towerX (k + 1)).act (syndrome (bdlIteratedBundled (k + 1)).code e'))) :
    multiscaleParityRulePrimal k (syndrome (bdlIteratedBundled (k + 1)).code e') +
        dualPairing (bdlIteratedLX (k + 1)) e' =
      multiscaleParityRulePrimal k (syndrome (bdlIteratedBundled (k + 1)).code e) +
        dualPairing (bdlIteratedLX (k + 1)) e := by
  by_contra hne
  rcases primal_pushedSyndrome_ne_zero_of_ball_discrepancy k (pow_lambda_nonneg k)
    (scaleDownRadius_pow_le k) e e' x0 hball hne with h | h
  · exact h (eq_zero_of_disjoint_image (baseX_mem_act k _) hd)
  · exact h (eq_zero_of_disjoint_image (baseX_mem_act k _) hd')

/-- A change of a chain in a ball of radius `Λ ^ (2k)` does not change the decoded parity of the
`Z`-check syndrome if no bottom vertex is violated. -/
theorem parity_eq_of_disjoint_baseZ [K : LocalCleaners] (k : ℕ) (x0 : Point3D)
    (e e' : (bdlIteratedBundled (k + 1)).Q → ZMod 2)
    (hball : ∀ q, e q ≠ e' q →
      (bdlIteratedBundled (k + 1)).code.posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k)))
    (hd : Disjoint (Finset.univ.image (baseZ k))
      ((towerZ (k + 1)).act (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) e)))
    (hd' : Disjoint (Finset.univ.image (baseZ k))
      ((towerZ (k + 1)).act (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) e'))) :
    multiscaleParityRuleDual k (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) e') +
        dualPairing (bdlIteratedLZ (k + 1)) e' =
      multiscaleParityRuleDual k (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) e) +
        dualPairing (bdlIteratedLZ (k + 1)) e := by
  by_contra hne
  rcases dual_pushedSyndrome_ne_zero_of_ball_discrepancy k (pow_lambda_nonneg k)
    (scaleDownRadius_pow_le k) e e' x0 hball hne with h | h
  · exact h (eq_zero_of_disjoint_image (baseZ_mem_act k _) hd)
  · exact h (eq_zero_of_disjoint_image (baseZ_mem_act k _) hd')

/-- The bottom vertices for the `X`-checks, for a code that is equal to the iterated code. -/
theorem exists_base_castX [K : LocalCleaners] (k : ℕ) {B : BundledCSSCode3D}
    (h : bdlIteratedBundled (k + 1) = B) :
    ∃ Base : Finset (Tower.castX h (towerX (k + 1))).V,
      Base.card ≤ Fintype.card (bdlIteratedBundled 1).M_X ∧
      (∀ v ∈ Base, k ≤ (Tower.castX h (towerX (k + 1))).gen v) ∧
      ∀ (x0 : Point3D) (e e' : B.Q → ZMod 2),
        (∀ q, e q ≠ e' q → B.code.posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k))) →
        Disjoint Base ((Tower.castX h (towerX (k + 1))).act (syndrome B.code e)) →
        Disjoint Base ((Tower.castX h (towerX (k + 1))).act (syndrome B.code e')) →
        transportRuleX h (multiscaleParityRulePrimal k) (syndrome B.code e') +
            dualPairing (transportBundledChain h (bdlIteratedLX (k + 1))) e' =
          transportRuleX h (multiscaleParityRulePrimal k) (syndrome B.code e) +
            dualPairing (transportBundledChain h (bdlIteratedLX (k + 1))) e := by
  subst h
  exact ⟨Finset.univ.image (baseX k), Finset.card_image_le, le_of_mem_image (gen_baseX k),
    parity_eq_of_disjoint_baseX k⟩

/-- The bottom vertices for the `Z`-checks, for a code that is equal to the iterated code. -/
theorem exists_base_castZ [K : LocalCleaners] (k : ℕ) {B : BundledCSSCode3D}
    (h : bdlIteratedBundled (k + 1) = B) :
    ∃ Base : Finset (Tower.castZ h (towerZ (k + 1))).V,
      Base.card ≤ Fintype.card (bdlRandomStepX (bdlIteratedBundled 0)).M_Z ∧
      (∀ v ∈ Base, k ≤ (Tower.castZ h (towerZ (k + 1))).gen v) ∧
      ∀ (x0 : Point3D) (e e' : B.Q → ZMod 2),
        (∀ q, e q ≠ e' q → B.code.posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k))) →
        Disjoint Base ((Tower.castZ h (towerZ (k + 1))).act (syndrome (dualCode B.code) e)) →
        Disjoint Base ((Tower.castZ h (towerZ (k + 1))).act (syndrome (dualCode B.code) e')) →
        transportRuleZ h (multiscaleParityRuleDual k) (syndrome (dualCode B.code) e') +
            dualPairing (transportBundledChain h (bdlIteratedLZ (k + 1))) e' =
          transportRuleZ h (multiscaleParityRuleDual k) (syndrome (dualCode B.code) e) +
            dualPairing (transportBundledChain h (bdlIteratedLZ (k + 1))) e := by
  subst h
  exact ⟨Finset.univ.image (baseZ k), Finset.card_image_le, le_of_mem_image (gen_baseZ k),
    parity_eq_of_disjoint_baseZ k⟩

end TowerBase

open TowerBase

/-- **The bottom level for the `X`-checks.** There is a set `Base` of boundedly many vertices with
`gen v ≥ k` such that the decoded parity of a chain does not change under a change of the chain in a
ball of radius `Λ ^ (2k)`, provided that no vertex of `Base` is violated for either chain. -/
theorem exists_baseX [K : LocalCleaners] :
    ∃ C₀ : ℕ, ∀ k, ∃ Base : Finset (memoryTowerX k).V, Base.card ≤ C₀ ∧
    (∀ v ∈ Base, k ≤ (memoryTowerX k).gen v) ∧
    ∀ (x0 : Point3D) (e e' : BDLWeldedQubit k → ZMod 2),
      (∀ q, e q ≠ e' q → (bdlWeldedCode k).posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k))) →
      Disjoint Base ((memoryTowerX k).act (syndrome (bdlWeldedCode k) e)) →
      Disjoint Base ((memoryTowerX k).act (syndrome (bdlWeldedCode k) e')) →
      psiX K k (syndrome (bdlWeldedCode k) e') + dualPairing (bdlWeldedLX k) e' =
        psiX K k (syndrome (bdlWeldedCode k) e) + dualPairing (bdlWeldedLX k) e :=
  ⟨_, fun k => exists_base_castX k (bdlIteratedBundled_eq (k + 1))⟩

/-- **The bottom level for the `Z`-checks.** There is a set `Base` of boundedly many vertices with
`gen v ≥ k` such that the decoded parity of a chain does not change under a change of the chain in a
ball of radius `Λ ^ (2k)`, provided that no vertex of `Base` is violated for either chain. -/
theorem exists_baseZ [K : LocalCleaners] :
    ∃ C₀ : ℕ, ∀ k, ∃ Base : Finset (memoryTowerZ k).V, Base.card ≤ C₀ ∧
    (∀ v ∈ Base, k ≤ (memoryTowerZ k).gen v) ∧
    ∀ (x0 : Point3D) (e e' : BDLWeldedQubit k → ZMod 2),
      (∀ q, e q ≠ e' q → (bdlWeldedCode k).posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k))) →
      Disjoint Base ((memoryTowerZ k).act (syndrome (dualCode (bdlWeldedCode k)) e)) →
      Disjoint Base ((memoryTowerZ k).act (syndrome (dualCode (bdlWeldedCode k)) e')) →
      psiZ K k (syndrome (dualCode (bdlWeldedCode k)) e') + dualPairing (bdlWeldedLZ k) e' =
        psiZ K k (syndrome (dualCode (bdlWeldedCode k)) e) + dualPairing (bdlWeldedLZ k) e :=
  ⟨_, fun k => exists_base_castZ k (bdlIteratedBundled_eq (k + 1))⟩

end SharedBath
