import SharedBath.Tower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A percolation bound for the violated checks

Let `T` be a good tower over the `X`-checks of a code. The main result of this file,
`Tower.Good.weight_active_le`, bounds the total weight of the syndromes for which a given vertex `v`
is violated. The hypothesis is that, for every chain `e`, the total weight of the syndromes that
contain the syndrome `∂e` is at most `A * exp (-(1497/2) * |∂e|)`.

The proof has two parts.

* *Counting.* In a finite graph in which every vertex has at most `D` neighbours, the sum of
  `(1 / (3 * (D + 1))) ^ |G|` over the connected sets `G` that contain a fixed vertex is at most
  `1`. This is proved with site percolation at density `p = 1 / (D + 1)`. The events "`G` is the
  cluster of `v`" are disjoint for different `G`, and each has probability
  `p ^ |G| * (1 - p) ^ |∂G|`, where `∂G` is the set of neighbours of `G` outside `G`.
* *Estimate.* If `v` is violated for a syndrome `s`, then the connected component `G` of `v` in the
  set of violated checks at all levels is the set of violated checks at all levels of a restriction
  of `s`. The number of violated checks at the top level of this restriction is at least
  `(11/54) * |G|` and at least `(27/16) ^ gen v`. The first bound pays for the counting, and the
  second one gives the result.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace Percolation

/-! ## Connected sets that contain a vertex -/

section Connected

variable {V : Type*} {Adj : V → V → Prop}

variable (Adj) in
/-- The set `G` contains `v`, and every vertex of `G` is reached from `v` by a path inside `G`. -/
def ConnectedFrom (v : V) (G : Finset V) : Prop :=
  v ∈ G ∧ ∀ u ∈ G, Relation.ReflTransGen (fun a b => Adj a b ∧ b ∈ G) v u

variable (Adj) in
open Classical in
/-- The vertices of `S` that are reached from `v` by a path inside `S`. -/
def component (v : V) (S : Finset V) : Finset V :=
  S.filter fun u => Relation.ReflTransGen (fun a b => Adj a b ∧ b ∈ S) v u

theorem mem_component {v u : V} {S : Finset V} :
    u ∈ component Adj v S ↔
      u ∈ S ∧ Relation.ReflTransGen (fun a b => Adj a b ∧ b ∈ S) v u := by
  simp [component]

theorem component_subset (v : V) (S : Finset V) : component Adj v S ⊆ S :=
  fun _ hu => (mem_component.mp hu).1

theorem self_mem_component {v : V} {S : Finset V} (hv : v ∈ S) : v ∈ component Adj v S :=
  mem_component.mpr ⟨hv, Relation.ReflTransGen.refl⟩

/-- The component of `v` in `S` is closed under neighbours in `S`. -/
theorem component_closed {v : V} {S : Finset V} :
    ∀ u ∈ component Adj v S, ∀ w ∈ S, Adj u w → w ∈ component Adj v S :=
  fun _ hu _ hw huw => mem_component.mpr ⟨hw, (mem_component.mp hu).2.tail ⟨huw, hw⟩⟩

/-- The component of `v` in `S` is connected. -/
theorem connectedFrom_component {v : V} {S : Finset V} (hv : v ∈ S) :
    ConnectedFrom Adj v (component Adj v S) := by
  refine ⟨self_mem_component hv, fun u hu => ?_⟩
  have hpath := (mem_component.mp hu).2
  clear hu
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hva hab ih =>
    exact ih.tail ⟨hab.1, mem_component.mpr ⟨hab.2, hva.tail hab⟩⟩

end Connected

/-! ## Boundaries and clusters -/

section Graph

variable {V : Type*} [Fintype V] {Adj : V → V → Prop}

variable (Adj) in
open Classical in
/-- The neighbours of `G` outside `G`. -/
def boundary (G : Finset V) : Finset V :=
  Finset.univ.filter fun b => b ∉ G ∧ ∃ a ∈ G, Adj a b

theorem mem_boundary {G : Finset V} {b : V} :
    b ∈ boundary Adj G ↔ b ∉ G ∧ ∃ a ∈ G, Adj a b := by
  simp [boundary]

theorem disjoint_boundary (G : Finset V) : Disjoint G (boundary Adj G) :=
  Finset.disjoint_left.mpr fun _ ha hb => (mem_boundary.mp hb).1 ha

/-- If `A` contains no neighbour of `G` outside `G`, and `v ∈ G`, then every connected subset of `A`
that contains `v` is contained in `G`. -/
theorem ConnectedFrom.subset {v : V} {G G' A : Finset V} (hv : v ∈ G)
    (hA : Disjoint A (boundary Adj G)) (hG' : ConnectedFrom Adj v G') (hG'A : G' ⊆ A) :
    G' ⊆ G := by
  intro u hu
  have hpath := hG'.2 u hu
  clear hu
  induction hpath with
  | refl => exact hv
  | @tail a b _ hab ih =>
    by_contra hb
    exact Finset.disjoint_left.mp hA (hG'A hab.2) (mem_boundary.mpr ⟨hb, a, ih, hab.1⟩)

/-- The occupied set `A` determines the cluster of `v`: at most one connected set `G` with `v ∈ G`
is contained in `A` and has its boundary outside `A`. -/
theorem ConnectedFrom.eq_of_cluster {v : V} {G G' A : Finset V}
    (hG : ConnectedFrom Adj v G) (hG' : ConnectedFrom Adj v G')
    (hGA : G ⊆ A) (hA : Disjoint A (boundary Adj G))
    (hG'A : G' ⊆ A) (hA' : Disjoint A (boundary Adj G')) : G = G' :=
  Finset.Subset.antisymm (ConnectedFrom.subset hG'.1 hA' hG hGA)
    (ConnectedFrom.subset hG.1 hA hG' hG'A)

open Classical in
/-- The boundary of `G` has at most `D * |G|` vertices when every vertex has at most `D`
neighbours. -/
theorem card_boundary_le {D : ℕ} (hD : ∀ a, (Finset.univ.filter fun b => Adj a b).card ≤ D)
    (G : Finset V) : (boundary Adj G).card ≤ D * G.card := by
  have hsub : boundary Adj G ⊆ G.biUnion fun a => Finset.univ.filter fun b => Adj a b := by
    intro b hb
    obtain ⟨-, a, ha, hab⟩ := mem_boundary.mp hb
    exact Finset.mem_biUnion.mpr ⟨a, ha, by simpa using hab⟩
  calc (boundary Adj G).card
      ≤ (G.biUnion fun a => Finset.univ.filter fun b => Adj a b).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ G, (Finset.univ.filter fun b => Adj a b).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ G, D := Finset.sum_le_sum fun a _ => hD a
    _ = D * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## Site percolation -/

open Classical in
/-- The probability, in site percolation with density `p`, that all vertices of `G` are occupied and
all vertices of a disjoint set `K` are empty. -/
theorem sum_occupied_eq (p : ℝ) {G K : Finset V} (hGK : Disjoint G K) :
    ∑ A : Finset V, (if G ⊆ A ∧ Disjoint A K then p ^ A.card * (1 - p) ^ Aᶜ.card else 0) =
      p ^ G.card * (1 - p) ^ K.card := by
  have hprod := Finset.prod_add (fun i : V => if i ∈ K then (0 : ℝ) else p)
    (fun i => if i ∈ G then (0 : ℝ) else 1 - p) Finset.univ
  have hleft : ∏ i : V, ((if i ∈ K then (0 : ℝ) else p) + if i ∈ G then (0 : ℝ) else 1 - p) =
      p ^ G.card * (1 - p) ^ K.card := by
    have hterm : ∀ i : V, ((if i ∈ K then (0 : ℝ) else p) + if i ∈ G then (0 : ℝ) else 1 - p) =
        (if i ∈ G then p else 1) * if i ∈ K then 1 - p else 1 := by
      intro i
      by_cases hG : i ∈ G
      · have hK : i ∉ K := Finset.disjoint_left.mp hGK hG
        simp [hG, hK]
      · by_cases hK : i ∈ K <;> simp [hG, hK]
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.prod_const,
      Finset.prod_const]
  rw [← hleft, hprod, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.compl_eq_univ_sdiff]
  split_ifs with h
  · have h1 : ∏ i ∈ A, (if i ∈ K then (0 : ℝ) else p) = p ^ A.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.disjoint_left.mp h.2 hi)
    have h2 : ∏ i ∈ Aᶜ, (if i ∈ G then (0 : ℝ) else 1 - p) = (1 - p) ^ Aᶜ.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi =>
        ite_eq_right fun hG => (Finset.mem_compl.mp hi) (h.1 hG)
    rw [h1, h2]
  · by_cases hGA : G ⊆ A
    · obtain ⟨i, hiA, hiK⟩ := Finset.not_disjoint_iff.mp fun hd => h ⟨hGA, hd⟩
      have h0 : ∏ i ∈ A, (if i ∈ K then (0 : ℝ) else p) = 0 :=
        Finset.prod_eq_zero hiA (ite_eq_left hiK)
      rw [h0, zero_mul]
    · obtain ⟨i, hiG, hiA⟩ := Finset.not_subset.mp hGA
      have h0 : ∏ i ∈ Aᶜ, (if i ∈ G then (0 : ℝ) else 1 - p) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hiA) (ite_eq_left hiG)
      rw [h0, mul_zero]

/-- The probabilities of the possible clusters of `v` in site percolation add up to at most `1`. -/
theorem sum_cluster_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : V)
    (C : Finset (Finset V)) (hC : ∀ G ∈ C, ConnectedFrom Adj v G) :
    ∑ G ∈ C, p ^ G.card * (1 - p) ^ (boundary Adj G).card ≤ 1 := by
  classical
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  calc ∑ G ∈ C, p ^ G.card * (1 - p) ^ (boundary Adj G).card
      = ∑ G ∈ C, ∑ A : Finset V, (if G ⊆ A ∧ Disjoint A (boundary Adj G) then
          p ^ A.card * (1 - p) ^ Aᶜ.card else 0) :=
        Finset.sum_congr rfl fun G _ => (sum_occupied_eq p (disjoint_boundary G)).symm
    _ = ∑ A : Finset V, ∑ G ∈ C, (if G ⊆ A ∧ Disjoint A (boundary Adj G) then
          p ^ A.card * (1 - p) ^ Aᶜ.card else 0) := Finset.sum_comm
    _ ≤ ∑ A : Finset V, p ^ A.card * (1 - p) ^ Aᶜ.card := by
        refine Finset.sum_le_sum fun A _ => ?_
        have hw : 0 ≤ p ^ A.card * (1 - p) ^ Aᶜ.card := by positivity
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_of_le_one_left hw ?_
        rw [Nat.cast_le_one, Finset.card_le_one]
        intro G hG G' hG'
        rw [Finset.mem_filter] at hG hG'
        exact (hC G hG.1).eq_of_cluster (hC G' hG'.1) hG.2.1 hG.2.2 hG'.2.1 hG'.2.2
    _ = 1 := by
        have h := Fintype.sum_pow_mul_eq_add_pow V p (1 - p)
        rw [add_sub_cancel, one_pow] at h
        exact (Finset.sum_congr rfl fun A _ => by rw [Finset.card_compl]).trans h

/-- `(1 - 1 / (D + 1)) ^ D ≥ 1/3`, because `(1 + 1 / D) ^ D ≤ e < 3`. -/
theorem one_third_le_pow (D : ℕ) : (1 / 3 : ℝ) ≤ (1 - 1 / ((D : ℝ) + 1)) ^ D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · norm_num
  · have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have h1 : 1 - 1 / ((D : ℝ) + 1) = (1 + 1 / (D : ℝ))⁻¹ := by
      field_simp
      ring
    have h2 : (1 + 1 / (D : ℝ)) ^ D ≤ 3 := by
      calc (1 + 1 / (D : ℝ)) ^ D ≤ Real.exp (1 / (D : ℝ)) ^ D := by
            gcongr
            rw [add_comm]
            exact Real.add_one_le_exp _
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
        _ ≤ 3 := Real.exp_one_lt_three.le
    rw [h1, inv_pow, one_div]
    exact inv_anti₀ (by positivity) h2

open Classical in
/-- **Counting lemma.** In a graph in which every vertex has at most `D` neighbours, the sum of
`(1 / (3 * (D + 1))) ^ |G|` over connected sets `G` that contain a given vertex is at most `1`. -/
theorem sum_connected_le_one {D : ℕ}
    (hD : ∀ a, (Finset.univ.filter fun b => Adj a b).card ≤ D) (v : V)
    (C : Finset (Finset V)) (hC : ∀ G ∈ C, ConnectedFrom Adj v G) :
    ∑ G ∈ C, (1 / (3 * ((D : ℝ) + 1))) ^ G.card ≤ 1 := by
  set p : ℝ := 1 / ((D : ℝ) + 1) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg D)
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  refine le_trans (Finset.sum_le_sum fun G _ => ?_) (sum_cluster_le_one hp0 hp1 v C hC)
  calc (1 / (3 * ((D : ℝ) + 1))) ^ G.card = p ^ G.card * (1 / 3) ^ G.card := by
        rw [← mul_pow, hp]
        congr 1
        field_simp
    _ ≤ p ^ G.card * ((1 - p) ^ D) ^ G.card := by
        gcongr
        exact one_third_le_pow D
    _ = p ^ G.card * (1 - p) ^ (D * G.card) := by rw [pow_mul]
    _ ≤ p ^ G.card * (1 - p) ^ (boundary Adj G).card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (card_boundary_le hD G))
          (pow_nonneg hp0 _)

end Graph

/-! ## Auxiliary estimates -/

/-- Union bound for a finite sum of nonnegative weights. -/
theorem sum_filter_le_sum_sum {Ω ι : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (E : Ω → Prop) (C : Finset ι) (P : ι → Ω → Prop) [DecidablePred E] [∀ i, DecidablePred (P i)]
    (h : ∀ ω, E ω → μ ω ≠ 0 → ∃ i ∈ C, P i ω) :
    ∑ ω with E ω, μ ω ≤ ∑ i ∈ C, ∑ ω with P i ω, μ ω := by
  calc ∑ ω with E ω, μ ω ≤ ∑ ω, ∑ i ∈ C, (if P i ω then μ ω else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnonneg : ∀ i ∈ C, 0 ≤ (if P i ω then μ ω else 0) := fun i _ => by
          split_ifs
          exacts [hμ ω, le_rfl]
        split_ifs with hE
        · by_cases h0 : μ ω = 0
          · exact h0.le.trans (Finset.sum_nonneg hnonneg)
          · obtain ⟨i, hi, hP⟩ := h ω hE h0
            exact (ite_eq_left hP).symm.le.trans (Finset.single_le_sum hnonneg hi)
        · exact Finset.sum_nonneg hnonneg
    _ = ∑ i ∈ C, ∑ ω, (if P i ω then μ ω else 0) := Finset.sum_comm
    _ = ∑ i ∈ C, ∑ ω with P i ω, μ ω :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm

theorem bdlSingleStepFactor_eq :
    WeldedHierarchy.bdlSingleStepFactor = 600 * (4002 * 5400000000000000000000000) ^ 2 := rfl

/-- The numerical inequality behind the choice of the constants. Here
`15983/108 = (1453/2) * (11/54)`, and `exp (15983/108)` exceeds `3 * (D + 1)` for the degree bound
`D` of the tower. -/
theorem exp_neg_le_inv_degree :
    Real.exp (-(15983 / 108)) ≤
      1 / (3 * (((32 + 1353 * WeldedHierarchy.bdlSingleStepFactor : ℕ) : ℝ) + 1)) := by
  have h1 : 3 * (((32 + 1353 * WeldedHierarchy.bdlSingleStepFactor : ℕ) : ℝ) + 1) ≤
      (2.7182818283 : ℝ) ^ 147 := by
    rw [bdlSingleStepFactor_eq]
    norm_num
  have h2 : (2.7182818283 : ℝ) ^ 147 ≤ Real.exp (15983 / 108) := by
    calc (2.7182818283 : ℝ) ^ 147 ≤ Real.exp 1 ^ 147 := by
          gcongr
          exact Real.exp_one_gt_d9.le
      _ = Real.exp 147 := by
          rw [← Real.exp_nat_mul]
          norm_num
      _ ≤ Real.exp (15983 / 108) := Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (h1.trans h2)

/-- The weight `exp (-(r + 1453/2) * m)` of a cluster with `n` violated checks at all levels and `m`
violated checks at the top level is at most `exp (-r * g)` times the counting factor of the
cluster. -/
theorem exp_weight_le {n m : ℕ} {g r : ℝ} (hr : 0 ≤ r) (hn : 11 * n ≤ 54 * m) (hg : g ≤ m) :
    Real.exp (-(r + 1453 / 2) * m) ≤ Real.exp (-r * g) *
      (1 / (3 * (((32 + 1353 * WeldedHierarchy.bdlSingleStepFactor : ℕ) : ℝ) + 1))) ^ n := by
  have hn' : (11 : ℝ) * n ≤ 54 * m := by exact_mod_cast hn
  have hg' : r * g ≤ r * m := mul_le_mul_of_nonneg_left hg hr
  calc Real.exp (-(r + 1453 / 2) * m)
      ≤ Real.exp (-r * g + n * -(15983 / 108)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-r * g) * Real.exp (-(15983 / 108)) ^ n := by
        rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
        gcongr
        exact exp_neg_le_inv_degree

/-- For a good tower, the violated checks at all levels determine the violated checks at the top
level. -/
theorem ne_zero_iff_of_act_eq {B : BundledCSSCode3D} {T : Tower B} {W : ℕ}
    (hT : T.Good W) {S S' : B.M_X → ZMod 2} (h : T.act S = T.act S') (x : B.M_X) :
    S x ≠ 0 ↔ S' x ≠ 0 := by
  rw [← hT.top_mem_act S x, ← hT.top_mem_act S' x, h]

end Percolation

open Percolation

open Classical in
/-- **Percolation bound.** Let `μ` be a nonnegative weight on realizable syndromes `S ω`. If the
weight of the syndromes that contain a given syndrome `∂e` is at most
`A * exp (-(r + 1453/2) * |∂e|)`, then the weight of the syndromes for which the vertex `v` of the
tower is violated is at most `A * exp (-r * (27/16) ^ gen v)`. -/
theorem Tower.Good.weight_active_le {B : BundledCSSCode3D} {T : Tower B} (hT : T.Good 54)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {S : Ω → B.M_X → ZMod 2}
    (hS : ∀ ω, μ ω ≠ 0 → ∃ e, syndrome B.code e = S ω) {A r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ e, ∑ ω with (∀ x, syndrome B.code e x ≠ 0 → S ω x ≠ 0), μ ω ≤
      A * Real.exp (-(r + 1453 / 2) * syndromeWeightNat (syndrome B.code e))) (v : T.V) :
    ∑ ω with v ∈ T.act (S ω), μ ω ≤ A * Real.exp (-r * (27 / 16 : ℝ) ^ T.gen v) := by
  have hA0 : 0 ≤ A :=
    nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun ω _ => hμ ω).trans (hA 0)) (Real.exp_pos _)
  -- `C` consists of the possible components of `v`. For `G ∈ C` the chain `e G` realizes `G`.
  let C : Finset (Finset T.V) := Finset.univ.filter fun G =>
    ConnectedFrom T.Adj v G ∧ ∃ e, T.act (syndrome B.code e) = G
  have hex : ∀ G : Finset T.V, ∃ e : B.Q → ZMod 2, G ∈ C → T.act (syndrome B.code e) = G := by
    intro G
    by_cases hG : G ∈ C
    · obtain ⟨e, he⟩ := (Finset.mem_filter.mp hG).2.2
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hG⟩
  choose e he using hex
  have hcover : ∀ ω, v ∈ T.act (S ω) → μ ω ≠ 0 →
      ∃ G ∈ C, ∀ x, syndrome B.code (e G) x ≠ 0 → S ω x ≠ 0 := by
    intro ω hv hω
    obtain ⟨e₀, he₀⟩ := hS ω hω
    rw [← he₀] at hv ⊢
    obtain ⟨e', he', hsub⟩ := hT.restrict e₀ (component T.Adj v (T.act (syndrome B.code e₀)))
      (component_subset _ _) component_closed
    have hG : component T.Adj v (T.act (syndrome B.code e₀)) ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, connectedFrom_component hv, e', he'⟩
    have hact := (he _ hG).trans he'.symm
    exact ⟨_, hG, fun x hx => hsub x ((ne_zero_iff_of_act_eq hT hact x).mp hx)⟩
  calc ∑ ω with v ∈ T.act (S ω), μ ω
      ≤ ∑ G ∈ C, ∑ ω with (∀ x, syndrome B.code (e G) x ≠ 0 → S ω x ≠ 0), μ ω :=
        sum_filter_le_sum_sum hμ _ C _ hcover
    _ ≤ ∑ G ∈ C, A * Real.exp (-r * (27 / 16 : ℝ) ^ T.gen v) *
          (1 / (3 * (((32 + 1353 * WeldedHierarchy.bdlSingleStepFactor : ℕ) : ℝ) + 1))) ^
            G.card := by
        refine Finset.sum_le_sum fun G hG => (hA (e G)).trans ?_
        have hact := he G hG
        have hcard := hT.card_act_le (e G)
        have hgen := hT.gen_le (e G) v (by rw [hact]; exact (Finset.mem_filter.mp hG).2.1.1)
        rw [hact] at hcard
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_weight_le hr hcard hgen) hA0
    _ = A * Real.exp (-r * (27 / 16 : ℝ) ^ T.gen v) * ∑ G ∈ C,
          (1 / (3 * (((32 + 1353 * WeldedHierarchy.bdlSingleStepFactor : ℕ) : ℝ) + 1))) ^
            G.card := by rw [Finset.mul_sum]
    _ ≤ A * Real.exp (-r * (27 / 16 : ℝ) ^ T.gen v) :=
        mul_le_of_le_one_right (mul_nonneg hA0 (Real.exp_pos _).le)
          (sum_connected_le_one hT.degree_le v C fun G hG => (Finset.mem_filter.mp hG).2.1)

end SharedBath
