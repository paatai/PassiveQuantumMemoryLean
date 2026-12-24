import SharedBath.GaugeRecovery
import SharedBath.GaugeSum
import SharedBath.Lattice
import SharedBath.RareEvent
import SharedBath.TowerGood
import SharedBath.TowerLocal

/-!
# The gauge bound

For every Pauli operator `g` with a nonempty flip set there is a sign function `σ` on syndromes that
reproduces the commutation signs of the local terms with `g`, up to events of total probability
`O(|flipSet k g|)`. This is `exists_gaugeBound`.

The sign function is `σ s = pauliSign (recovery k s) g`, where `recovery k s` is the recovery Pauli
operator of the cluster hierarchies. Let the local term with chains `c` change the syndrome `s` into
`s ∆ flipSet k c`. The product of the two recovery operators and `c` violates no check. If no
violated check of the hierarchies is close to the term, then this product is supported near the
term, and it commutes with `g` when `g` violates no check near the term (`sign_eq`). So a term far
from the flip set of `g` is bad only if a rare event happens near the term (`sum_bad_le`). The
suprema of these probabilities over all admissible weights are summed over all terms with
`GaugeSum.exists_sum_le`.
-/

noncomputable section

namespace SharedBath

open Finset WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped symmDiff

namespace Gauge

open GaugeGeometry GaugeRecovery GaugeSum

/-! ## The sign function away from the violated checks -/

/-- The topological order radius of the memory code of side `bdlLambda ^ (2 * k + 4)` is at least
`bdlLambda ^ (2 * k)`. -/
theorem pow_le_linearTQORadius (k : ℕ) : bdlLambda ^ (2 * k) ≤ bdlLinearTQORadius k := by
  have h0 : (bdlLambda : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bdlLambda_pos.ne'
  have h : cStarBDL * (bdlBoxSide k : ℝ) = ((bdlLambda ^ (2 * k) : ℕ) : ℝ) := by
    dsimp only [cStarBDL, bdlBoxSide, bdlHierarchySteps, bBDL]
    push_cast
    rw [pow_add]
    field_simp
  unfold bdlLinearTQORadius
  rw [h, Nat.floor_natCast]

/-- If the two recovery chains change only near the term `c`, and `g` violates no check near the
term, then the sign function reproduces the commutation sign of `c` and `g`. -/
theorem sign_eq [K : LocalCleaners] {k R ρ : ℕ} {x : Site k} {c g : PauliChain k} {r : ℝ}
    (hc : ∀ p, c.1 p ≠ 0 ∨ c.2 p ≠ 0 → p.1 ∈ boxCube x R) (hR : R ≤ ρ) (hr : |r| ≤ ρ)
    (hρ : 2 * ρ + 1 ≤ bdlLinearTQORadius k)
    (hg : ∀ j ∈ flipSet k g, ρ + collarConstRCABDL * (2 * ρ + 1) < boxDist x (checkSite j))
    (g₀ : PauliChain k)
    (hX : ∀ q, recoverX k (syndrome (bdlWeldedCode k) (bdlPullChain k (g₀ + c).1)) q ≠
      recoverX k (syndrome (bdlWeldedCode k) (bdlPullChain k g₀.1)) q →
      (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) r)
    (hZ : ∀ q, recoverZ k (syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k (g₀ + c).2)) q ≠
      recoverZ k (syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k g₀.2)) q →
      (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) r) :
    pauliSign (recovery k (flipSet k g₀ ∆ flipSet k c)) g *
      pauliSign (recovery k (flipSet k g₀)) g = pauliSign c g := by
  have hrec := flipSet_recovery (k := k) (memoryTowerX_good k).syndrome_recover
    (memoryTowerZ_good k).syndrome_recover
  have hF : flipSet k (recovery k (flipSet k (g₀ + c)) + recovery k (flipSet k g₀) + c) = ∅ := by
    rw [flipSet_add, flipSet_add, hrec, hrec, flipSet_add, symmDiff_assoc]
    exact symmDiff_self _
  have h := pauliSign_eq_one hF (boxDist_le_of_loop_ne_zero hc hR hr g₀ hX hZ) hρ hg
  rw [pauliSign_add_left, pauliSign_add_left] at h
  rw [← flipSet_add]
  rcases pauliSign_eq k c g with hs | hs <;> rw [hs] at h ⊢ <;> linarith

/-! ## The probability of a bad term -/

theorem sum_filter_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) {P : Ω → Prop}
    {_ : DecidablePred P} : ∑ s with P s, μ s ≤ ∑ s, μ s :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => hμ s

/-- The union bound over the vertices of a finite set `Near`. -/
theorem sum_not_disjoint_le {Ω V : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {Near : Finset V} {act : Ω → Finset V} {_ : DecidablePred fun s => ¬ Disjoint Near (act s)}
    {_ : ∀ v, DecidablePred fun s => v ∈ act s} {p : ℝ} {C₀ : ℕ} (hp : 0 ≤ p)
    (hcard : Near.card ≤ C₀) (h : ∀ v ∈ Near, ∑ s with v ∈ act s, μ s ≤ p) :
    ∑ s with ¬ Disjoint Near (act s), μ s ≤ C₀ * p := by
  calc ∑ s with ¬ Disjoint Near (act s), μ s
      ≤ ∑ s, ∑ v ∈ Near, (if v ∈ act s then μ s else 0) := by
        rw [sum_filter]
        refine sum_le_sum fun s _ => ?_
        have hnn : ∀ v ∈ Near, 0 ≤ (if v ∈ act s then μ s else 0) := fun v _ => by
          split_ifs
          · exact hμ s
          · exact le_rfl
        by_cases hs : Disjoint Near (act s)
        · rw [ite_eq_right (not_not.mpr hs)]
          exact sum_nonneg hnn
        · rw [ite_eq_left hs]
          obtain ⟨v, hv, hva⟩ := not_disjoint_iff.mp hs
          exact (ite_eq_left hva).ge.trans (single_le_sum hnn hv)
    _ = ∑ v ∈ Near, ∑ s with v ∈ act s, μ s := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => (sum_filter _ _).symm
    _ ≤ Near.card * p := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ h
    _ ≤ C₀ * p := by gcongr

/-- If one of four events happens whenever `P` happens with positive weight, then the weight of `P`
is at most four times a common bound of the weights of these events. -/
theorem sum_le_four_mul {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {P E₁ E₂ E₃ E₄ : Ω → Prop} {_ : DecidablePred P} {_ : DecidablePred E₁} {_ : DecidablePred E₂}
    {_ : DecidablePred E₃} {_ : DecidablePred E₄}
    (h : ∀ s, μ s ≠ 0 → P s → E₁ s ∨ E₂ s ∨ E₃ s ∨ E₄ s) {p : ℝ}
    (h₁ : ∑ s with E₁ s, μ s ≤ p) (h₂ : ∑ s with E₂ s, μ s ≤ p) (h₃ : ∑ s with E₃ s, μ s ≤ p)
    (h₄ : ∑ s with E₄ s, μ s ≤ p) : ∑ s with P s, μ s ≤ 4 * p := by
  rw [sum_filter] at h₁ h₂ h₃ h₄ ⊢
  have hnn : ∀ (E : Ω → Prop) [DecidablePred E] s, 0 ≤ (if E s then μ s else 0) := fun E _ s => by
    split_ifs
    · exact hμ s
    · exact le_rfl
  calc ∑ s, (if P s then μ s else 0)
      ≤ ∑ s, ((if E₁ s then μ s else 0) + (if E₂ s then μ s else 0) + (if E₃ s then μ s else 0) +
          (if E₄ s then μ s else 0)) := by
        refine sum_le_sum fun s _ => ?_
        have n₁ := hnn E₁ s
        have n₂ := hnn E₂ s
        have n₃ := hnn E₃ s
        have n₄ := hnn E₄ s
        by_cases hs : μ s = 0
        · simp only [hs, ite_self, add_zero, le_refl]
        by_cases hP : P s
        · rw [ite_eq_left hP]
          rcases h s hs hP with hE | hE | hE | hE
          · rw [ite_eq_left hE] at n₁ ⊢
            linarith
          · rw [ite_eq_left hE] at n₂ ⊢
            linarith
          · rw [ite_eq_left hE] at n₃ ⊢
            linarith
          · rw [ite_eq_left hE] at n₄ ⊢
            linarith
        · rw [ite_eq_right hP]
          linarith
    _ ≤ 4 * p := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
        linarith

theorem exp_gen_le_decay {n a : ℕ} (h : n ≤ 2 * a + 1) :
    Real.exp (-22 * (27 / 16 : ℝ) ^ a) ≤ decay n := by
  unfold decay
  have h1 : (27 / 16 : ℝ) ^ ((n - 1) / 2) ≤ (27 / 16 : ℝ) ^ a :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact Real.exp_le_exp.mpr (by linarith)

open Classical in
/-- The probability that a vertex of `Near` is violated in the hierarchy of the `X`-checks, after a
shift of the syndrome by `m`. -/
theorem sum_near_X_le [K : LocalCleaners] {k n C₀ h : ℕ} {μ : Finset (Check k) → ℝ}
    (hμ : Admissible (flipSet k) 750 (499 / 500) μ) {m : Finset (Check k)}
    (hm : Realizable (flipSet k) m) (hmh : m.card ≤ h) {Near : Finset (memoryTowerX k).V}
    (hcard : Near.card ≤ C₀) (hgen : ∀ v ∈ Near, n ≤ 2 * (memoryTowerX k).gen v + 1) :
    ∑ s with ¬ Disjoint Near ((memoryTowerX k).act (bdlPullSynX k (boolSyndrome (s ∆ m)))), μ s ≤
      C₀ * (Real.exp (1500 * h) * decay n) := by
  have hd := decay_nonneg n
  refine sum_not_disjoint_le hμ.nonneg (by positivity) hcard fun v hv =>
    (sum_active_X_le (T := 750) (r := 22) (by norm_num) (by norm_num) (by norm_num)
      hμ hm v).trans ?_
  have := exp_gen_le_decay (hgen v hv)
  have h1 : (m.card : ℝ) ≤ h := by exact_mod_cast hmh
  have h2 : Real.exp (2 * 750 * m.card) ≤ Real.exp (1500 * h) :=
    Real.exp_le_exp.mpr (by linarith)
  gcongr

open Classical in
/-- The probability that a vertex of `Near` is violated in the hierarchy of the `Z`-checks, after a
shift of the syndrome by `m`. -/
theorem sum_near_Z_le [K : LocalCleaners] {k n C₀ h : ℕ} {μ : Finset (Check k) → ℝ}
    (hμ : Admissible (flipSet k) 750 (499 / 500) μ) {m : Finset (Check k)}
    (hm : Realizable (flipSet k) m) (hmh : m.card ≤ h) {Near : Finset (memoryTowerZ k).V}
    (hcard : Near.card ≤ C₀) (hgen : ∀ v ∈ Near, n ≤ 2 * (memoryTowerZ k).gen v + 1) :
    ∑ s with ¬ Disjoint Near ((memoryTowerZ k).act (bdlPullSynZ k (boolSyndrome (s ∆ m)))), μ s ≤
      C₀ * (Real.exp (1500 * h) * decay n) := by
  have hd := decay_nonneg n
  refine sum_not_disjoint_le hμ.nonneg (by positivity) hcard fun v hv =>
    (sum_active_Z_le (T := 750) (r := 22) (by norm_num) (by norm_num) (by norm_num)
      hμ hm v).trans ?_
  have := exp_gen_le_decay (hgen v hv)
  have h1 : (m.card : ℝ) ≤ h := by exact_mod_cast hmh
  have h2 : Real.exp (2 * 750 * m.card) ≤ Real.exp (1500 * h) :=
    Real.exp_le_exp.mpr (by linarith)
  gcongr

/-- A local change of a chain on the lattice changes the chain of the welded code only in a ball. -/
theorem posQ_mem_ball_of_pullChain_ne {k R : ℕ} {x : Site k} {a c : Chain k}
    (hc : ∀ p, c p ≠ 0 → p.1 ∈ boxCube x R) {q : BDLWeldedQubit k}
    (hq : bdlPullChain k (a + c) q ≠ bdlPullChain k a q) :
    (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) (2 * R + 4) := by
  refine posQ_mem_ball (hc (bdlQubitSiteSlot k q) fun h => hq ?_)
  change a _ + c _ = a _
  rw [h, add_zero]

/-- The event that the sign function `pauliSign (recovery k ·) g` does not reproduce the commutation
sign of the term `c` with `g`. -/
def Bad [K : LocalCleaners] {k : ℕ} (c g : PauliChain k) (s : Finset (Check k)) : Prop :=
  Realizable (flipSet k) (s ∆ flipSet k c) ∧
    pauliSign (recovery k (s ∆ flipSet k c)) g * pauliSign (recovery k s) g ≠ pauliSign c g

/-- If `g` violates no check within a distance of order `ρ` of the term `c`, and the recovery chains
are local at the scale `n`, then the term is bad with probability at most of order `decay n`. -/
theorem sum_bad_le [K : LocalCleaners] {k n R ρ C₀ h : ℕ} {r : ℝ} {x : Site k} {c g : PauliChain k}
    (hlocX : (memoryTowerX k).LocalAt (2 * R + 4) r C₀ n)
    (hlocZ : (memoryTowerZ k).LocalAt (2 * R + 4) r C₀ n)
    (hc : ∀ p, c.1 p ≠ 0 ∨ c.2 p ≠ 0 → p.1 ∈ boxCube x R) (hR : R ≤ ρ) (hr : |r| ≤ ρ)
    (hρ : 2 * ρ + 1 ≤ bdlLinearTQORadius k)
    (hg : ∀ j ∈ flipSet k g, ρ + collarConstRCABDL * (2 * ρ + 1) < boxDist x (checkSite j))
    (hh : (flipSet k c).card ≤ h) {μ : Finset (Check k) → ℝ}
    (hμ : Admissible (flipSet k) 750 (499 / 500) μ) {_ : DecidablePred (Bad c g)} :
    ∑ s with Bad c g s, μ s ≤ 4 * C₀ * Real.exp (1500 * h) * decay n := by
  classical
  obtain ⟨NX, hNX, hgX, hX⟩ := hlocX (bdlGridCenter k x)
  obtain ⟨NZ, hNZ, hgZ, hZ⟩ := hlocZ (bdlGridCenter k x)
  have h0 : Realizable (flipSet k) ∅ := ⟨0, flipSet_zero k⟩
  have h0h : (∅ : Finset (Check k)).card ≤ h := by simp
  have hc' : Realizable (flipSet k) (flipSet k c) := ⟨c, rfl⟩
  refine (sum_le_four_mul hμ.nonneg ?_ (sum_near_X_le hμ h0 h0h hNX hgX)
    (sum_near_X_le hμ hc' hh hNX hgX) (sum_near_Z_le hμ h0 h0h hNZ hgZ)
    (sum_near_Z_le hμ hc' hh hNZ hgZ)).trans (le_of_eq (by ring))
  rintro s hs ⟨-, hbad⟩
  obtain ⟨g₀, rfl⟩ := hμ.realizable s hs
  by_contra hno
  simp only [not_or, not_not] at hno
  obtain ⟨h1, h2, h3, h4⟩ := hno
  have hbot : flipSet k g₀ ∆ ∅ = flipSet k g₀ := symmDiff_bot _
  rw [hbot, pullSynX_flipSet] at h1
  rw [hbot, pullSynZ_flipSet] at h3
  rw [← flipSet_add, pullSynX_flipSet] at h2
  rw [← flipSet_add, pullSynZ_flipSet] at h4
  exact hbad (sign_eq hc hR hr hρ hg g₀
    (hX _ _ (fun q hq => posQ_mem_ball_of_pullChain_ne (fun p hp => hc p (Or.inl hp)) hq) h2 h1)
    (hZ _ _ (fun q hq => posQ_mem_ball_of_pullChain_ne (fun p hp => hc p (Or.inr hp)) hq) h4 h3))

/-- The numerical relations between the length scales. The term `c` and the change of the recovery
operators are contained in a ball of radius `K * b ^ n`. -/
theorem scale_bounds {K b n c k : ℕ} (κ : ℕ) (hb : 1 ≤ b) (hc : 2 * K + 1 ≤ b ^ c)
    (hn : n + c ≤ 2 * k) :
    K ≤ K * b ^ n ∧ 2 * (K * b ^ n) + 1 ≤ b ^ (2 * k) ∧
      K * b ^ n + κ * (2 * (K * b ^ n) + 1) ≤ (K + κ * (2 * K + 1)) * b ^ n := by
  have h1 : 1 ≤ b ^ n := Nat.one_le_pow _ _ hb
  have h2 : 2 * (K * b ^ n) + 1 ≤ (2 * K + 1) * b ^ n := by nlinarith
  refine ⟨Nat.le_mul_of_pos_right K h1, h2.trans ?_, ?_⟩
  · calc (2 * K + 1) * b ^ n ≤ b ^ c * b ^ n := Nat.mul_le_mul_right _ hc
      _ = b ^ (n + c) := by rw [← pow_add, Nat.add_comm]
      _ ≤ b ^ (2 * k) := Nat.pow_le_pow_right hb hn
  · calc K * b ^ n + κ * (2 * (K * b ^ n) + 1) ≤ K * b ^ n + κ * ((2 * K + 1) * b ^ n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left κ h2) _
      _ = (K + κ * (2 * K + 1)) * b ^ n := by ring

end Gauge

open Gauge GaugeGeometry GaugeRecovery GaugeSum in
seal pauliSign in
open Classical in
/-- For every Pauli operator `g` with a nonempty flip set there is a sign function on syndromes that
reproduces the commutation signs of the local terms with `g`, up to events of total probability
at most `Cstar * |flipSet k g|`. The constant depends only on the side `R` of the supports of the
terms and on the number `D` of terms per corner. -/
theorem exists_gaugeBound [K : LocalCleaners] (R D : ℕ) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧ ∃ k₁ : ℕ, ∀ k, k₁ ≤ k →
    ∀ (Λ : Type) [Fintype Λ] (L : LabelFamily (sideLength k) qCodeBDL Λ R D),
      L.data.GaugeBound 750 (499 / 500) Cstar := by
  obtain ⟨C₀, C₁, hloc⟩ := exists_memoryTower_localAt (2 * R + 4)
  obtain ⟨h, hh⟩ := exists_flipSet_card_le R
  have hb : 1 < bdlLambda := one_lt_two.trans_le two_le_b_bdl
  obtain ⟨K, hKR, hKC⟩ : ∃ K : ℕ, R ≤ K ∧ |C₁| ≤ K := by
    refine ⟨max R ⌈|C₁|⌉₊, le_max_left _ _, (Nat.le_ceil _).trans ?_⟩
    exact_mod_cast le_max_right _ _
  obtain ⟨c, hc⟩ : ∃ c, 2 * K + 1 ≤ bdlLambda ^ c := ⟨2 * K + 1, (Nat.lt_pow_self hb).le⟩
  obtain ⟨Cstar, hC, hsum⟩ := exists_sum_le D (K + collarConstRCABDL * (2 * K + 1)) bdlLambda c
    hb.le (A := 4 * C₀ * Real.exp (1500 * h)) (by positivity)
  refine ⟨Cstar, hC, c, fun k hk Λ _ L g hg => ?_⟩
  let weights : Λ → Set ℝ := fun ℓ => {x | ∃ μ, Admissible (flipSet k) 750 (499 / 500) μ ∧
    x = ∑ s with Realizable L.data.syn (s ∆ L.data.mask ℓ) ∧
      pauliSign (recovery k (s ∆ L.data.mask ℓ)) g * pauliSign (recovery k s) g ≠ L.data.sgn g ℓ,
        μ s}
  have hle : ∀ ℓ, ∀ x ∈ weights ℓ, x ≤ 1 := by
    rintro ℓ x ⟨μ, hμ, rfl⟩
    exact (sum_filter_le hμ.nonneg).trans hμ.total
  refine ⟨fun s => pauliSign (recovery k s) g, fun s => pauliSign_eq k _ g,
    fun ℓ => sSup (weights ℓ), fun ℓ => Real.sSup_nonneg ?_, ?_, fun μ hμ ℓ =>
      le_csSup ⟨1, hle ℓ⟩ ⟨μ, hμ, rfl⟩⟩
  · rintro x ⟨μ, hμ, rfl⟩
    exact sum_nonneg fun s _ => hμ.nonneg s
  refine hsum k (flipSet k g).card Λ _
    (fun n ℓ => ∃ j ∈ flipSet k g, boxDist (L.corner ℓ) (checkSite j) ≤
      (K + collarConstRCABDL * (2 * K + 1)) * bdlLambda ^ n)
    (by omega) (card_pos.mpr hg) (fun ℓ => Real.sSup_le (hle ℓ) zero_le_one)
    (fun n hn ℓ hfar => ?_) (fun n => ?_) ?_
  · refine Real.sSup_le ?_ (mul_nonneg (by positivity) (decay_nonneg n))
    rintro x ⟨μ, hμ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := scale_bounds (n := n) (k := k) collarConstRCABDL hb.le hc (by omega)
    obtain ⟨hX, hZ⟩ := hloc k n (by omega)
    have hr : |C₁ * (bdlLambda : ℝ) ^ n| ≤ ((K * bdlLambda ^ n : ℕ) : ℝ) := by
      have hbn : (0 : ℝ) ≤ (bdlLambda : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
      rw [abs_mul, abs_of_nonneg hbn]
      push_cast
      gcongr
    exact sum_bad_le hX hZ (L.supported ℓ) (hKR.trans h1) hr (h2.trans (pow_le_linearTQORadius k))
      (fun j hj => h3.trans_lt (not_le.mp fun hle => hfar ⟨j, hj, hle⟩))
      (hh k _ _ (L.supported ℓ)) hμ
  · convert card_near_le L.multiplicity (flipSet k g) checkSite _
  · exact card_label_le L.multiplicity

end SharedBath
