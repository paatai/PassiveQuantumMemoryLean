import SharedBath.Lattice
import SharedBath.Percolation
import SharedBath.TowerBase
import SharedBath.TowerGood

/-!
# The decoder sign fails only on a rare event

The sign functions `signX` and `signZ` of the decoder should satisfy
`sign (s ∆ flipSet g) * sign s = pauliSign g (logical)` for every local Pauli operator `g`. This
file proves that the identity holds for all realizable syndromes outside a set `Bad`, and that for
an admissible weight the probability of `s ∈ Bad` or `s ∆ flipSet g ∈ Bad` is at most
`C exp (-r w)`, with a constant `C` that depends only on the side of a cube that contains the
support of `g`, on the rate `r` and on the inverse temperature `T` in the window bound. The rate is
`22` for `T = 750`, and it can be `45` for `T = 1500`.

* The set `Bad` consists of the syndromes for which one of boundedly many vertices of the two
  cluster hierarchies is violated. Each of these vertices lies at least `k` cleaned steps below the
  top level.
* The window bound of an admissible weight gives the hypothesis of the percolation estimate, also
  after a shift of the syndrome by a fixed realizable set `m`, at the cost of a factor
  `exp (2 T |m|)`. This gives `sum_active_X_le` and `sum_active_Z_le`.
-/

noncomputable section

namespace SharedBath

open scoped symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder
open SharedBath.Lattice

namespace RareEvent

/-! ## Elementary estimates for weights -/

/-- The weight of an event is monotone. The instances are implicit arguments, so that the lemma
applies to every choice of decision procedures. -/
lemma sum_filter_mono {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {p q : Ω → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ ω, p ω → q ω) :
    ∑ ω with p ω, μ ω ≤ ∑ ω with q ω, μ ω :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.mp hω).2⟩)
    fun ω _ _ => hμ ω

/-- The union bound for two events, for every choice of decision procedures. -/
lemma sum_or_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {p q : Ω → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} {dpq : DecidablePred fun ω => p ω ∨ q ω} :
    ∑ ω with p ω ∨ q ω, μ ω ≤ ∑ ω with p ω, μ ω + ∑ ω with q ω, μ ω := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have h := hμ ω
  by_cases hp : p ω <;> by_cases hq : q ω <;> simp [hp, hq, h]

/-- The union bound for finitely many events with a common bound, for every choice of decision
procedures. -/
lemma sum_exists_le {Ω ι : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (t : Finset ι)
    {E : ι → Ω → Prop} {dE : ∀ i, DecidablePred (E i)}
    {dt : DecidablePred fun ω => ∃ i ∈ t, E i ω} {A : ℝ}
    (hA : ∀ i ∈ t, ∑ ω with E i ω, μ ω ≤ A) :
    ∑ ω with ∃ i ∈ t, E i ω, μ ω ≤ t.card * A := by
  have hterm : ∀ ω i, 0 ≤ if E i ω then μ ω else 0 := fun ω i => by
    split_ifs
    exacts [hμ ω, le_rfl]
  calc ∑ ω with ∃ i ∈ t, E i ω, μ ω
      ≤ ∑ ω, ∑ i ∈ t, if E i ω then μ ω else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun ω _ => ?_
        split_ifs with h
        · obtain ⟨i, hi, hE⟩ := h
          calc μ ω = if E i ω then μ ω else 0 := by simp [hE]
            _ ≤ _ := Finset.single_le_sum (f := fun i => if E i ω then μ ω else 0)
              (fun j _ => hterm ω j) hi
        · exact Finset.sum_nonneg fun j _ => hterm ω j
    _ = ∑ i ∈ t, ∑ ω with E i ω, μ ω := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
    _ ≤ ∑ _i ∈ t, A := Finset.sum_le_sum hA
    _ = t.card * A := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The window bound for a syndrome that is shifted by a fixed set `m`. -/
lemma sum_subset_shift_le {I Γ : Type} [Fintype I] [DecidableEq I] {syn : Γ → Finset I}
    {μ : Finset I → ℝ} {T r : ℝ} (hT : 0 ≤ T) (hr : r + 1453 / 2 ≤ T * (499 / 500))
    (hμ : Admissible syn T (499 / 500) μ) (g : Γ) (m : Finset I) :
    ∑ s with syn g ⊆ s ∆ m, μ s ≤
      Real.exp (2 * T * m.card) * Real.exp (-(r + 1453 / 2) * (syn g).card) := by
  have hsub : ∀ s, syn g ⊆ s ∆ m → syn g \ (syn g ∩ m) ⊆ s := by
    intro s hs j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.mp hj
    have hjm : j ∉ m := fun h => hj2 (Finset.mem_inter.mpr ⟨hj1, h⟩)
    rcases Finset.mem_symmDiff.mp (hs hj1) with h | h
    · exact h.1
    · exact absurd h.1 hjm
  have hcard : ((syn g ∩ m).card : ℝ) ≤ m.card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  refine (sum_filter_mono hμ.nonneg hsub).trans
    ((hμ.window g (syn g ∩ m) Finset.inter_subset_left).trans ?_)
  rw [← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hcard hT
  have h2 := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (syn g).card)
  exact Real.exp_le_exp.mpr (by linarith)

/-! ## The two parts of a syndrome -/

/-- An `X`-check of the welded code is violated in the syndrome `s` exactly when `s` contains its
label. -/
lemma bdlPullSynX_ne_zero {k : ℕ} {s : Finset (Check k)} {mX : BDLWeldedCheckX k} :
    bdlPullSynX k (boolSyndrome s) mX ≠ 0 ↔ bdlCheckXSlot k mX ∈ s := by
  rw [bdlPullSynX, boolToZMod2_ne_zero, boolSyndrome, decide_eq_true_iff]

/-- A `Z`-check of the welded code is violated in the syndrome `s` exactly when `s` contains its
label. -/
lemma bdlPullSynZ_ne_zero {k : ℕ} {s : Finset (Check k)} {mZ : BDLWeldedCheckZ k} :
    bdlPullSynZ k (boolSyndrome s) mZ ≠ 0 ↔ bdlCheckZSlot k mZ ∈ s := by
  rw [bdlPullSynZ, boolToZMod2_ne_zero, boolSyndrome, decide_eq_true_iff]

/-- The `X`-check part of the flip set of `Z(a) X(b)` is the syndrome of `a`. -/
lemma bdlPullSynX_flipSet (k : ℕ) (g : PauliChain k) :
    bdlPullSynX k (boolSyndrome (flipSet k g)) =
      syndrome (bdlWeldedCode k) (bdlPullChain k g.1) := by
  rw [boolSyndrome_flipSet, bdlPullSynX_staticCSSPauliFlip]

/-- The `Z`-check part of the flip set of `Z(a) X(b)` is the syndrome of `b`. -/
lemma bdlPullSynZ_flipSet (k : ℕ) (g : PauliChain k) :
    bdlPullSynZ k (boolSyndrome (flipSet k g)) =
      syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k g.2) := by
  rw [boolSyndrome_flipSet, bdlPullSynZ_staticCSSPauliFlip]

/-- The number of checks flipped by `Z(e)` is the weight of the syndrome of `e`. -/
lemma card_flipSet_push_X (k : ℕ) (e : BDLWeldedQubit k → ZMod 2) :
    (flipSet k (bdlPushChain k e, 0)).card =
      syndromeWeightNat (syndrome (bdlWeldedCode k) e) := by
  rw [flipSet_push_X, Finset.card_image_of_injective _ (bdlCheckXSlot_injective k),
    syndromeWeightNat]

/-- The number of checks flipped by `X(e)` is the weight of the syndrome of `e` in the dual
code. -/
lemma card_flipSet_push_Z (k : ℕ) (e : BDLWeldedQubit k → ZMod 2) :
    (flipSet k (0, bdlPushChain k e)).card =
      syndromeWeightNat (syndrome (dualCode (bdlWeldedCode k)) e) := by
  rw [flipSet_push_Z, Finset.card_image_of_injective _ (bdlCheckZSlot_injective k),
    syndromeWeightNat]

end RareEvent

open SharedBath.RareEvent

open Classical in
/-- The probability that the vertex `v` is violated after a shift of the syndrome by `m`. -/
theorem sum_active_X_le [K : LocalCleaners] {k : ℕ} {μ : Finset (Check k) → ℝ} {T r : ℝ}
    (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hr : r + 1453 / 2 ≤ T * (499 / 500))
    (hμ : Admissible (flipSet k) T (499 / 500) μ) {m : Finset (Check k)}
    (hm : Realizable (flipSet k) m) (v : (memoryTowerX k).V) :
    ∑ s with v ∈ (memoryTowerX k).act (bdlPullSynX k (boolSyndrome (s ∆ m))), μ s ≤
      Real.exp (2 * T * m.card) * Real.exp (-r * (27 / 16 : ℝ) ^ (memoryTowerX k).gen v) := by
  refine (memoryTowerX_good k).weight_active_le hμ.nonneg
    (S := fun s => bdlPullSynX k (boolSyndrome (s ∆ m))) (fun s hs => ?_) hr0
    (fun e : BDLWeldedQubit k → ZMod 2 => ?_) v
  · obtain ⟨g₀, rfl⟩ := hμ.realizable s hs
    obtain ⟨g₁, rfl⟩ := hm
    refine ⟨bdlPullChain k (g₀ + g₁).1, ?_⟩
    rw [← flipSet_add, bdlPullSynX_flipSet]
    rfl
  · have hbound := sum_subset_shift_le hT hr hμ (bdlPushChain k e, 0) m
    rw [card_flipSet_push_X] at hbound
    refine (sum_filter_mono hμ.nonneg fun s hs => ?_).trans hbound
    rw [flipSet_push_X]
    intro j hj
    obtain ⟨mX, hmX, rfl⟩ := Finset.mem_image.mp hj
    exact bdlPullSynX_ne_zero.mp (hs mX (Finset.mem_filter.mp hmX).2)

open Classical in
/-- The probability that the vertex `v` is violated after a shift of the syndrome by `m`. -/
theorem sum_active_Z_le [K : LocalCleaners] {k : ℕ} {μ : Finset (Check k) → ℝ} {T r : ℝ}
    (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hr : r + 1453 / 2 ≤ T * (499 / 500))
    (hμ : Admissible (flipSet k) T (499 / 500) μ) {m : Finset (Check k)}
    (hm : Realizable (flipSet k) m) (v : (memoryTowerZ k).V) :
    ∑ s with v ∈ (memoryTowerZ k).act (bdlPullSynZ k (boolSyndrome (s ∆ m))), μ s ≤
      Real.exp (2 * T * m.card) * Real.exp (-r * (27 / 16 : ℝ) ^ (memoryTowerZ k).gen v) := by
  refine (memoryTowerZ_good k).weight_active_le hμ.nonneg
    (S := fun s => bdlPullSynZ k (boolSyndrome (s ∆ m))) (fun s hs => ?_) hr0
    (fun e : BDLWeldedQubit k → ZMod 2 => ?_) v
  · obtain ⟨g₀, rfl⟩ := hμ.realizable s hs
    obtain ⟨g₁, rfl⟩ := hm
    refine ⟨bdlPullChain k (g₀ + g₁).2, ?_⟩
    rw [← flipSet_add, bdlPullSynZ_flipSet]
    rfl
  · have hbound := sum_subset_shift_le hT hr hμ (0, bdlPushChain k e) m
    rw [card_flipSet_push_Z] at hbound
    refine (sum_filter_mono hμ.nonneg fun s hs => ?_).trans hbound
    rw [flipSet_push_Z]
    intro j hj
    obtain ⟨mZ, hmZ, rfl⟩ := Finset.mem_image.mp hj
    exact bdlPullSynZ_ne_zero.mp (hs mZ (Finset.mem_filter.mp hmZ).2)

namespace RareEvent

/-! ## The signs of the decoder under a local change of the syndrome -/

/-- A qubit whose site lies in a cube of side `R` is close to the corner of the cube, on the length
scale `Λ ^ (2 k)` of the code, as soon as `k ≥ R + 2`. -/
lemma posQ_mem_ball3D_of_mem_boxCube {k R : ℕ} (hk : R + 2 ≤ k) {x : Site k}
    {q : BDLWeldedQubit k} (hq : (bdlQubitSiteSlot k q).1 ∈ boxCube x R) :
    (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) ((bdlLambda : ℝ) ^ (2 * k)) := by
  have hball : distSq3D ((bdlWeldedCode k).posQ q) (bdlGridCenter k (bdlGridVertexQ k q)) ≤
      2 ^ 2 := posQ_mem_ball3D_two_of_bdlGridVertexQ_eq k _ q rfl
  have hsite : ∀ μ, (x μ).val ≤ (bdlGridVertexQ k q μ).val ∧
      (bdlGridVertexQ k q μ).val < (x μ).val + R := (Finset.mem_filter.mp hq).2
  have hcoord : ∀ μ, ((bdlWeldedCode k).posQ q μ -
      bdlGridCenter k (bdlGridVertexQ k q) μ) ^ 2 ≤ 2 ^ 2 →
      ((bdlWeldedCode k).posQ q μ - bdlGridCenter k x μ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    intro μ h
    have h1 : ((x μ).val : ℝ) ≤ (bdlGridVertexQ k q μ).val := by exact_mod_cast (hsite μ).1
    have h2 : ((bdlGridVertexQ k q μ).val : ℝ) ≤ (x μ).val + R := by
      exact_mod_cast (hsite μ).2.le
    have h3 := abs_le_of_sq_le_sq' h (by norm_num)
    have h4 : (R : ℝ) + 2 ≤ k := by exact_mod_cast hk
    have h5 : bdlGridCenter k (bdlGridVertexQ k q) μ - bdlGridCenter k x μ =
        (bdlGridVertexQ k q μ).val - (x μ).val := by
      simp only [bdlGridCenter]
      ring
    exact sq_le_sq' (by linarith [h3.1]) (by linarith [h3.2])
  have hpow : 2 * (k : ℝ) ≤ (bdlLambda : ℝ) ^ (2 * k) := by
    have h1 : ((2 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ (2 * k) ≤ (bdlLambda : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [bdlLambda_ge_10000]) _
    push_cast at h1
    exact h1.trans h2
  rw [distSq3D] at hball
  have hs0 := sq_nonneg ((bdlWeldedCode k).posQ q 0 - bdlGridCenter k (bdlGridVertexQ k q) 0)
  have hs1 := sq_nonneg ((bdlWeldedCode k).posQ q 1 - bdlGridCenter k (bdlGridVertexQ k q) 1)
  have hs2 := sq_nonneg ((bdlWeldedCode k).posQ q 2 - bdlGridCenter k (bdlGridVertexQ k q) 2)
  change distSq3D _ _ ≤ _
  calc distSq3D ((bdlWeldedCode k).posQ q) (bdlGridCenter k x)
      ≤ (k : ℝ) ^ 2 + (k : ℝ) ^ 2 + (k : ℝ) ^ 2 :=
        add_le_add (add_le_add (hcoord 0 (by linarith)) (hcoord 1 (by linarith)))
          (hcoord 2 (by linarith))
    _ ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    _ ≤ ((bdlLambda : ℝ) ^ (2 * k)) ^ 2 := pow_le_pow_left₀ (by positivity) hpow 2

/-- The commutation sign of `Z(a) X(b)` with the logical `X` is given by the parity of the overlap
of `a` with the logical chain. -/
lemma pauliSign_logicalX (k : ℕ) (g : PauliChain k) : pauliSign g (logicalX k) =
    if dualPairing (bdlWeldedLX k) (bdlPullChain k g.1) = 0 then 1 else -1 := by
  have h : ∑ p, g.1 p * (logicalX k).2 p + ∑ p, g.2 p * (logicalX k).1 p =
      dualPairing (bdlWeldedLX k) (bdlPullChain k g.1) := by
    rw [← sum_mul_bdlPushChain_eq_dualPairing_bdlPullChain]
    simp [logicalX]
  rw [pauliSign, h]

/-- The commutation sign of `Z(a) X(b)` with the logical `Z` is given by the parity of the overlap
of `b` with the logical chain. -/
lemma pauliSign_logicalZ (k : ℕ) (g : PauliChain k) : pauliSign g (logicalZ k) =
    if dualPairing (bdlWeldedLZ k) (bdlPullChain k g.2) = 0 then 1 else -1 := by
  have h : ∑ p, g.1 p * (logicalZ k).2 p + ∑ p, g.2 p * (logicalZ k).1 p =
      dualPairing (bdlWeldedLZ k) (bdlPullChain k g.2) := by
    rw [← sum_mul_bdlPushChain_eq_dualPairing_bdlPullChain]
    simp [logicalZ]
  rw [pauliSign, h]

/-- If `a' + (b + c) = a + b` modulo two, then the product of the signs of `a'` and `a` is the sign
of `c`. -/
lemma sign_mul_sign_of_eq {a a' b c : ZMod 2} (h : a' + (b + c) = a + b) :
    (if a' = 0 then (1 : ℝ) else -1) * (if a = 0 then 1 else -1) = if c = 0 then 1 else -1 := by
  have hc : a' + a = c := by
    revert h
    revert a a' b c
    decide
  rw [← sign_add, hc]

/-- If no vertex of the base set `B` is violated, neither before nor after a local change of the
syndrome, then the product of the signs `signX` is the commutation sign with the logical `X`. -/
lemma signX_mul_signX [K : LocalCleaners] {k R : ℕ} (hk : R + 2 ≤ k) {B : Finset (memoryTowerX k).V}
    (hB : ∀ (x0 : Point3D) (e e' : BDLWeldedQubit k → ZMod 2),
      (∀ q, e q ≠ e' q → (bdlWeldedCode k).posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k))) →
      Disjoint B ((memoryTowerX k).act (syndrome (bdlWeldedCode k) e)) →
      Disjoint B ((memoryTowerX k).act (syndrome (bdlWeldedCode k) e')) →
      psiX K k (syndrome (bdlWeldedCode k) e') + dualPairing (bdlWeldedLX k) e' =
        psiX K k (syndrome (bdlWeldedCode k) e) + dualPairing (bdlWeldedLX k) e)
    {x : Site k} {g : PauliChain k} (hg : ∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R)
    {s : Finset (Check k)} (hs : Realizable (flipSet k) s)
    (h1 : Disjoint B ((memoryTowerX k).act (bdlPullSynX k (boolSyndrome s))))
    (h2 : Disjoint B ((memoryTowerX k).act (bdlPullSynX k (boolSyndrome (s ∆ flipSet k g))))) :
    signX k (s ∆ flipSet k g) * signX k s = pauliSign g (logicalX k) := by
  obtain ⟨g₀, rfl⟩ := hs
  rw [bdlPullSynX_flipSet] at h1
  rw [← flipSet_add, bdlPullSynX_flipSet] at h2
  have hdiff : ∀ q, bdlPullChain k g₀.1 q ≠ bdlPullChain k (g₀ + g).1 q →
      (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) ((bdlLambda : ℝ) ^ (2 * k)) := by
    intro q hq
    refine posQ_mem_ball3D_of_mem_boxCube hk (hg _ (Or.inl fun h0 => hq ?_))
    change g₀.1 _ = g₀.1 _ + g.1 _
    rw [h0, add_zero]
  have h := hB _ _ _ hdiff h1 h2
  rw [← flipSet_add, signX, signX, bdlPullSynX_flipSet, bdlPullSynX_flipSet, pauliSign_logicalX]
  refine sign_mul_sign_of_eq (b := dualPairing (bdlWeldedLX k) (bdlPullChain k g₀.1)) ?_
  rw [← dualPairing_add_right_zmod2]
  exact h

/-- If no vertex of the base set `B` is violated, neither before nor after a local change of the
syndrome, then the product of the signs `signZ` is the commutation sign with the logical `Z`. -/
lemma signZ_mul_signZ [K : LocalCleaners] {k R : ℕ} (hk : R + 2 ≤ k) {B : Finset (memoryTowerZ k).V}
    (hB : ∀ (x0 : Point3D) (e e' : BDLWeldedQubit k → ZMod 2),
      (∀ q, e q ≠ e' q → (bdlWeldedCode k).posQ q ∈ ball3D x0 ((bdlLambda : ℝ) ^ (2 * k))) →
      Disjoint B ((memoryTowerZ k).act (syndrome (dualCode (bdlWeldedCode k)) e)) →
      Disjoint B ((memoryTowerZ k).act (syndrome (dualCode (bdlWeldedCode k)) e')) →
      psiZ K k (syndrome (dualCode (bdlWeldedCode k)) e') + dualPairing (bdlWeldedLZ k) e' =
        psiZ K k (syndrome (dualCode (bdlWeldedCode k)) e) + dualPairing (bdlWeldedLZ k) e)
    {x : Site k} {g : PauliChain k} (hg : ∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R)
    {s : Finset (Check k)} (hs : Realizable (flipSet k) s)
    (h1 : Disjoint B ((memoryTowerZ k).act (bdlPullSynZ k (boolSyndrome s))))
    (h2 : Disjoint B ((memoryTowerZ k).act (bdlPullSynZ k (boolSyndrome (s ∆ flipSet k g))))) :
    signZ k (s ∆ flipSet k g) * signZ k s = pauliSign g (logicalZ k) := by
  obtain ⟨g₀, rfl⟩ := hs
  rw [bdlPullSynZ_flipSet] at h1
  rw [← flipSet_add, bdlPullSynZ_flipSet] at h2
  have hdiff : ∀ q, bdlPullChain k g₀.2 q ≠ bdlPullChain k (g₀ + g).2 q →
      (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) ((bdlLambda : ℝ) ^ (2 * k)) := by
    intro q hq
    refine posQ_mem_ball3D_of_mem_boxCube hk (hg _ (Or.inr fun h0 => hq ?_))
    change g₀.2 _ = g₀.2 _ + g.2 _
    rw [h0, add_zero]
  have h := hB _ _ _ hdiff h1 h2
  rw [← flipSet_add, signZ, signZ, bdlPullSynZ_flipSet, bdlPullSynZ_flipSet, pauliSign_logicalZ]
  refine sign_mul_sign_of_eq (b := dualPairing (bdlWeldedLZ k) (bdlPullChain k g₀.2)) ?_
  rw [← dualPairing_add_right_zmod2]
  exact h

/-! ## The bad syndromes -/

open Classical in
/-- The syndromes for which a vertex of `BX` or of `BZ` is violated. -/
def badSet [K : LocalCleaners] (k : ℕ) (BX : Finset (memoryTowerX k).V)
    (BZ : Finset (memoryTowerZ k).V) :
    Finset (Finset (Check k)) :=
  Finset.univ.filter fun s =>
    (∃ v ∈ BX, v ∈ (memoryTowerX k).act (bdlPullSynX k (boolSyndrome s))) ∨
      ∃ v ∈ BZ, v ∈ (memoryTowerZ k).act (bdlPullSynZ k (boolSyndrome s))

/-- If a syndrome is not bad, then no vertex of `BX` and no vertex of `BZ` is violated. -/
lemma disjoint_of_notMem_badSet [K : LocalCleaners] {k : ℕ} {BX : Finset (memoryTowerX k).V}
    {BZ : Finset (memoryTowerZ k).V} {s : Finset (Check k)} (hs : s ∉ badSet k BX BZ) :
    Disjoint BX ((memoryTowerX k).act (bdlPullSynX k (boolSyndrome s))) ∧
      Disjoint BZ ((memoryTowerZ k).act (bdlPullSynZ k (boolSyndrome s))) := by
  have h := fun h' => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h'⟩)
  exact ⟨Finset.disjoint_left.mpr fun v hv hv' => h (Or.inl ⟨v, hv, hv'⟩),
    Finset.disjoint_left.mpr fun v hv hv' => h (Or.inr ⟨v, hv, hv'⟩)⟩

/-- The bound for one violated vertex is uniform in the vertices of generation at least `k` and in
the shifts by at most `h` checks. -/
lemma exp_mul_exp_gen_le {k n c h : ℕ} {T r : ℝ} (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hn : k ≤ n)
    (hc : c ≤ h) :
    Real.exp (2 * T * c) * Real.exp (-r * (27 / 16 : ℝ) ^ n) ≤
      Real.exp (2 * T * h) * Real.exp (-r * w k) := by
  have h1 : w k ≤ (27 / 16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h2 : (c : ℝ) ≤ h := by exact_mod_cast hc
  have h3 := mul_le_mul_of_nonneg_left h1 hr0
  have h4 := mul_le_mul_of_nonneg_left h2 hT
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

open Classical in
/-- The probability that the syndrome is bad after a shift by a realizable set `m`. -/
lemma sum_mem_badSet_le [K : LocalCleaners] {k : ℕ} {μ : Finset (Check k) → ℝ} {T r : ℝ}
    (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hr : r + 1453 / 2 ≤ T * (499 / 500))
    (hμ : Admissible (flipSet k) T (499 / 500) μ) {m : Finset (Check k)}
    (hm : Realizable (flipSet k) m) {h : ℕ} (hmh : m.card ≤ h) {BX : Finset (memoryTowerX k).V}
    {BZ : Finset (memoryTowerZ k).V} (hX : ∀ v ∈ BX, k ≤ (memoryTowerX k).gen v)
    (hZ : ∀ v ∈ BZ, k ≤ (memoryTowerZ k).gen v) :
    ∑ s with s ∆ m ∈ badSet k BX BZ, μ s ≤
      (BX.card + BZ.card) * (Real.exp (2 * T * h) * Real.exp (-r * w k)) := by
  have h1 : ∑ s with ∃ v ∈ BX, v ∈ (memoryTowerX k).act (bdlPullSynX k (boolSyndrome (s ∆ m))),
      μ s ≤ BX.card * (Real.exp (2 * T * h) * Real.exp (-r * w k)) :=
    sum_exists_le hμ.nonneg BX fun v hv =>
      (sum_active_X_le hT hr0 hr hμ hm v).trans (exp_mul_exp_gen_le hT hr0 (hX v hv) hmh)
  have h2 : ∑ s with ∃ v ∈ BZ, v ∈ (memoryTowerZ k).act (bdlPullSynZ k (boolSyndrome (s ∆ m))),
      μ s ≤ BZ.card * (Real.exp (2 * T * h) * Real.exp (-r * w k)) :=
    sum_exists_le hμ.nonneg BZ fun v hv =>
      (sum_active_Z_le hT hr0 hr hμ hm v).trans (exp_mul_exp_gen_le hT hr0 (hZ v hv) hmh)
  rw [add_mul]
  refine le_trans ?_ ((sum_or_le (dpq := fun _ => Classical.propDecidable _) hμ.nonneg).trans
    (add_le_add h1 h2))
  exact sum_filter_mono hμ.nonneg fun s hs => (Finset.mem_filter.mp hs).2

end RareEvent

open Classical in
/-- For operators supported in a cube of side `R`, the signs of the decoder change by the
commutation sign with the logical operators, except on a set of syndromes whose probability is at
most `C exp (-r w)` for every admissible weight, also after the change of the syndrome. -/
theorem exists_rare_event [K : LocalCleaners] (R : ℕ) {T r : ℝ} (hT : 0 ≤ T) (hr0 : 0 ≤ r)
    (hr : r + 1453 / 2 ≤ T * (499 / 500)) : ∃ C : ℝ, 0 ≤ C ∧ ∃ k₁ : ℕ, ∀ k, k₁ ≤ k →
    ∃ Bad : Finset (Finset (Check k)),
      ∀ (x : Site k) (g : PauliChain k),
        (∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R) →
        (∀ s, Realizable (flipSet k) s → s ∉ Bad → s ∆ flipSet k g ∉ Bad →
          signX k (s ∆ flipSet k g) * signX k s = pauliSign g (logicalX k) ∧
          signZ k (s ∆ flipSet k g) * signZ k s = pauliSign g (logicalZ k)) ∧
        ∀ μ, Admissible (flipSet k) T (499 / 500) μ →
          ∑ s with (s ∈ Bad ∨ s ∆ flipSet k g ∈ Bad), μ s ≤ C * Real.exp (-r * w k) := by
  obtain ⟨CX, hCX⟩ := exists_baseX
  obtain ⟨CZ, hCZ⟩ := exists_baseZ
  obtain ⟨h, hh⟩ := exists_flipSet_card_le R
  refine ⟨2 * ((CX + CZ) * Real.exp (2 * T * h)), by positivity, R + 2, fun k hk => ?_⟩
  obtain ⟨BX, hBX, hgenX, hsignX⟩ := hCX k
  obtain ⟨BZ, hBZ, hgenZ, hsignZ⟩ := hCZ k
  refine ⟨badSet k BX BZ, fun x g hg => ⟨fun s hs h1 h2 => ?_, fun μ hμ => ?_⟩⟩
  · obtain ⟨h1X, h1Z⟩ := disjoint_of_notMem_badSet h1
    obtain ⟨h2X, h2Z⟩ := disjoint_of_notMem_badSet h2
    exact ⟨signX_mul_signX hk hsignX hg hs h1X h2X, signZ_mul_signZ hk hsignZ hg hs h1Z h2Z⟩
  · have hcard : (BX.card : ℝ) + BZ.card ≤ CX + CZ := by exact_mod_cast add_le_add hBX hBZ
    have hbound : ((BX.card : ℝ) + BZ.card) * (Real.exp (2 * T * h) * Real.exp (-r * w k)) ≤
        (CX + CZ) * (Real.exp (2 * T * h) * Real.exp (-r * w k)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have hzero := sum_mem_badSet_le hT hr0 hr hμ ⟨0, flipSet_zero k⟩ (h := h) (by simp) hgenX hgenZ
    have hshift := sum_mem_badSet_le hT hr0 hr hμ ⟨g, rfl⟩ (hh k x g hg) hgenX hgenZ
    have hzero' : ∑ s with s ∈ badSet k BX BZ, μ s ≤
        (BX.card + BZ.card) * (Real.exp (2 * T * h) * Real.exp (-r * w k)) := by
      refine (sum_filter_mono hμ.nonneg fun s hs => ?_).trans hzero
      rwa [← Finset.bot_eq_empty, symmDiff_bot]
    refine (sum_or_le hμ.nonneg).trans ((add_le_add (hzero'.trans hbound)
      (hshift.trans hbound)).trans (le_of_eq ?_))
    ring

end SharedBath
