import Mathlib.Analysis.SpecificLimits.Normed
import Proofs.HierarchicalClusterDecoder.DecoderDefsAndCellGrowth
import SharedBath.ClockModel
import SharedBath.Lattice

/-!
# The parameters of the clock model

The clock of the bath in the proof of Theorem 4 needs one site for each of its steps, and these
sites must not carry a qubit of the code. This file shows that there are enough of them if the
memory is large (`ClockData.exists_params`).

The code is obtained by `k + 1` renormalization cycles from a code with 9 cells, that is, qubits and
checks. Each cycle multiplies the number of cells at most by `F ^ 2`, where `F = 600 (4002 Λ) ^ 2`
and `Λ` is the scale of the lattice. The number of sites is `N = Λ ^ (6 k + 12)`, so it grows by the
factor `Λ ^ 6` per cycle. Since `2 F ^ 2 ≤ Λ ^ 6`, the number `n` of qubits satisfies
`(n + 1) 2 ^ (k + 1) ≤ N` (`succ_qubitCount_mul_le`). The number of steps of the clock is at most
`n + 1` times a polynomial in `k`, hence for large `k` it is smaller than the number of free sites.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace ClockParameters

/-! ## The number of qubits and the number of sites -/

/-- The lattice has `siteCount k` sites. -/
theorem card_site (k : ℕ) : Fintype.card (Site k) = siteCount k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- The number of qubits is multiplied at most by the square of the step factor for each level. -/
theorem qubitCount_le_pow (k : ℕ) :
    qubitCount k ≤ 9 * (WeldedHierarchy.bdlSingleStepFactor ^ 2) ^ (k + 1) := by
  have h : qubitCount k ≤ bundledCellCount (bdlWeldedBundled k) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact h.trans (bundledCellCount_iterated_le (k + 1))

/-- The square of the step factor is of order `a ^ 4` in the scale `a` of the lattice. -/
lemma two_mul_sq_le {a : ℕ} (ha : 10 ^ 12 ≤ a) :
    2 * (600 * (2 * (2 * 1000 + 1) * a) ^ 2) ^ 2 ≤ a ^ 6 := by
  have h1 : (10 ^ 12) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
  calc 2 * (600 * (2 * (2 * 1000 + 1) * a) ^ 2) ^ 2 = 2 * 600 ^ 2 * 4002 ^ 4 * a ^ 4 := by ring
    _ ≤ a ^ 2 * a ^ 4 := Nat.mul_le_mul_right _ (le_trans (by norm_num) h1)
    _ = a ^ 6 := by ring

/-- The scale `Λ` of the lattice is large. -/
lemma le_bdlLambda : 10 ^ 12 ≤ bdlLambda := by
  unfold bdlLambda
  norm_num

/-- For each level the number of sites grows at least by twice the factor of the number of
qubits. -/
lemma two_mul_stepFactor_sq_le : 2 * WeldedHierarchy.bdlSingleStepFactor ^ 2 ≤ bdlLambda ^ 6 := by
  have h : WeldedHierarchy.bdlSingleStepFactor = 600 * (2 * (2 * 1000 + 1) * bdlLambda) ^ 2 := rfl
  rw [h]
  exact two_mul_sq_le le_bdlLambda

/-- The number of sites is `Λ ^ (6 k + 12)`. -/
lemma siteCount_eq (k : ℕ) : siteCount k = bdlLambda ^ 6 * (bdlLambda ^ 6) ^ (k + 1) := by
  have h : sideLength k = bdlLambda ^ (2 * k + 4) := sideLength_eq k
  rw [siteCount, h]
  generalize bdlLambda = a
  ring

/-- The number of sites exceeds the number of qubits by a factor that grows exponentially. -/
theorem succ_qubitCount_mul_le (k : ℕ) : (qubitCount k + 1) * 2 ^ (k + 1) ≤ siteCount k := by
  have h1 := qubitCount_le_pow k
  have h2 := two_mul_stepFactor_sq_le
  have h3 : 10 ≤ bdlLambda ^ 6 :=
    ((by norm_num : 10 ≤ 10 ^ 12).trans le_bdlLambda).trans (Nat.le_self_pow (by norm_num) _)
  rw [siteCount_eq]
  generalize WeldedHierarchy.bdlSingleStepFactor ^ 2 = F at h1 h2
  generalize bdlLambda ^ 6 = a at h2 h3 ⊢
  calc (qubitCount k + 1) * 2 ^ (k + 1)
      ≤ (9 * F ^ (k + 1) + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ h1)
    _ = 9 * (2 * F) ^ (k + 1) + 2 ^ (k + 1) := by ring
    _ ≤ 9 * a ^ (k + 1) + a ^ (k + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
          (Nat.pow_le_pow_left (by omega) _)
    _ = 10 * a ^ (k + 1) := by ring
    _ ≤ a * a ^ (k + 1) := Nat.mul_le_mul_right _ h3

/-! ## Free sites -/

/-- If the number of sites exceeds the number of qubits by at least `m`, then there are `m` sites
that carry no qubit of the code. -/
theorem exists_free_sites {k m : ℕ} (h : m + qubitCount k ≤ siteCount k) :
    ∃ f : Fin m → Site k, Function.Injective f ∧ ∀ x q, f x ≠ bdlGridVertexQ k q := by
  classical
  let S : Finset (Site k) := (Finset.univ.image (bdlGridVertexQ k))ᶜ
  have hS : m ≤ S.card := by
    have h1 : (Finset.univ.image (bdlGridVertexQ k)).card ≤ qubitCount k := Finset.card_image_le
    rw [Finset.card_compl, card_site]
    omega
  obtain ⟨e⟩ : Nonempty (Fin m ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, Fintype.card_coe])
  refine ⟨fun x => (e x).1, fun x y hxy => e.injective (Subtype.ext hxy), fun x q hxq => ?_⟩
  exact Finset.mem_compl.1 (e x).2 (Finset.mem_image.2 ⟨q, Finset.mem_univ q, hxq.symm⟩)

/-! ## Pauli operators on one slot -/

seal bdlBoxSide in
/-- A Pauli operator on one slot flips a bounded number of checks. The bound does not depend on the
size of the lattice. -/
theorem exists_card_flipSet_slotPart_le : ∃ h : ℕ, 0 < h ∧ ∀ (k : ℕ) (g : PauliChain k)
    (p : BoxSlot3D (sideLength k) qCodeBDL), (flipSet k (slotPart g p)).card ≤ h := by
  obtain ⟨h, hh⟩ := exists_flipSet_card_le 1
  refine ⟨h + 1, h.succ_pos, fun k g p => (hh k p.1 (slotPart g p) fun p' hp' => ?_).trans
    (Nat.le_succ h)⟩
  have h1 : p' = p := by
    by_contra hne
    simp [slotPart, hne] at hp'
  rw [h1]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ⟨le_rfl, Nat.lt_succ_self _⟩⟩

/-! ## The number of steps -/

/-- A polynomial of degree four is eventually smaller than the exponential function. -/
lemma exists_mul_pow_le (c : ℕ) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → c * (k + 1) ^ 4 ≤ 2 ^ (k + 1) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (one_lt_two (α := ℝ))
  have hc : (0 : ℝ) < 1 / ((c : ℝ) + 1) := by positivity
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hc))
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 := hk₀ (k + 1) (hk.trans (Nat.le_succ k))
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h2 : ((c * (k + 1) ^ 4 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
    push_cast at h1 ⊢
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) 4]
  exact_mod_cast h2

/-- The number of steps of the clock plus the number `n` of qubits is at most `n + 1` times a
polynomial in `m = k + 1`. -/
lemma steps_le {h m n : ℕ} (hm : 0 < m) :
    m ^ 4 + 8 * h * (n + m) * m + n + m ^ 4 + n ≤ (n + 1) * ((4 + 16 * h) * m ^ 4) := by
  have h1 : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m
  have h2 : m * m ≤ m ^ 4 := by
    calc m * m = m ^ 2 := (sq m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
  have h3 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m hm
  calc m ^ 4 + 8 * h * (n + m) * m + n + m ^ 4 + n
      = 2 * m ^ 4 + 8 * h * n * m + 8 * h * (m * m) + 2 * n * 1 := by ring
    _ ≤ 2 * m ^ 4 + 8 * h * n * m ^ 4 + 8 * h * m ^ 4 + 2 * n * m ^ 4 := by gcongr
    _ ≤ 2 * m ^ 4 + 8 * h * n * m ^ 4 + 8 * h * m ^ 4 + 2 * n * m ^ 4 +
        (2 * m ^ 4 + 8 * h * n * m ^ 4 + 8 * h * m ^ 4 + 2 * n * m ^ 4) := Nat.le_add_right _ _
    _ = (n + 1) * ((4 + 16 * h) * m ^ 4) := by ring

end ClockParameters

open ClockParameters

/-! ## The number of qubits and the parameters -/

/-- The number of qubits of the code is at most a constant times the number of sites. -/
theorem qubitCount_le (k : ℕ) : qubitCount k ≤ qCodeBDL * siteCount k := by
  have h := Fintype.card_le_of_injective _ (bdlQubitSiteSlot_injective k)
  rwa [Fintype.card_prod, card_site, Fintype.card_fin, mul_comm] at h

/-- For large `k` there is room for the clock model with these parameters. -/
theorem ClockData.exists_params : ∃ (h k₀ : ℕ), 0 < h ∧ ∀ k : ℕ, k₀ ≤ k →
    ∃ Y : ClockData k, Y.κ = k + 1 ∧ Y.idle = (k + 1) ^ 4 ∧ Y.h = h ∧
      Y.ramp = 8 * h * (qubitCount k + (k + 1)) * (k + 1) := by
  obtain ⟨h, h0, hh⟩ := exists_card_flipSet_slotPart_le
  obtain ⟨k₀, hk₀⟩ := exists_mul_pow_le (4 + 16 * h)
  refine ⟨h, k₀, h0, fun k hk => ?_⟩
  obtain ⟨f, hf, hfree⟩ := exists_free_sites (k := k)
    (m := (k + 1) ^ 4 + 8 * h * (qubitCount k + (k + 1)) * (k + 1) + qubitCount k + (k + 1) ^ 4)
    ((steps_le k.succ_pos).trans
      ((Nat.mul_le_mul_left _ (hk₀ k hk)).trans (succ_qubitCount_mul_le k)))
  exact ⟨{
    κ := k + 1
    κ_pos := k.succ_pos
    idle := (k + 1) ^ 4
    ramp := 8 * h * (qubitCount k + (k + 1)) * (k + 1)
    h := h
    h_pos := h0
    card_flipSet_le := hh k
    site := f
    site_injective := hf
    site_free := hfree }, rfl, rfl, rfl, rfl⟩

end SharedBath
