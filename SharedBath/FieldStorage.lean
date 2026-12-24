import SharedBath.FieldCouplingModel
import SharedBath.Main
import SharedBath.FieldComparison
import SharedBath.FieldMoments

/-!
# The storage bound for the Hamiltonian with a cutoff

This file proves the storage bound of Theorem 3 of the note for the Hamiltonian in which every mode
has the finitely many levels `0, …, d` (`exists_cutoffChannel_bound`). The constants do not depend
on the cutoff `d`, on the number of modes, or on the finite-dimensional part of the bath.

The contacts form a syndrome model whose terms are Pauli components of the bounded contacts and
Pauli strings multiplied by contractions and fields, see
`FieldCouplingModel.exists_fieldCouplingModel`. The reversal of signs changes the partition function
by a bounded factor (`partition_scale_withFields_le`). This gives a bound for the second moments of
the commutators of the Hamiltonian with the decoded observables (`withFields_second_moment_le`), and
`diamondNorm_swapEvolveRead_sub_id_le` turns it into a bound for the storage channel.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff ENNReal ComplexOrder Matrix.Norms.L2Operator
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace FieldStorage

/-! ## Constants -/

/-- The coupling constant of the theorem: a bound `J` for the local terms and for the fields that
satisfies the smallness conditions of the estimates for the Gibbs state. -/
theorem exists_coupling_constant (d h : ℕ) (T : ℝ) {Cstar : ℝ} (hCstar : 0 ≤ Cstar) :
    ∃ J : ℝ, 0 < J ∧ 16 * J * d * Real.exp (4 * h * T) ≤ 1 / 1000 ∧
      8 * J * Cstar * Real.exp (4 * h * T) ≤ 1 / 1000 := by
  set e := Real.exp (4 * h * T)
  have he0 : 0 < e := Real.exp_pos _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hde : 0 ≤ (d : ℝ) * e := mul_nonneg hd0 he0.le
  have hCe : 0 ≤ Cstar * e := mul_nonneg hCstar he0.le
  set q : ℝ := 16 * (d * e) + 8 * (Cstar * e) + 1
  have hq0 : 0 < q := by linarith
  have hJ0 : 0 < 1 / 1000 / q := by positivity
  have hJq : 1 / 1000 / q * q = 1 / 1000 := by field_simp
  refine ⟨1 / 1000 / q, hJ0, ?_, ?_⟩
  · calc 16 * (1 / 1000 / q) * d * e = 1 / 1000 / q * (16 * (d * e)) := by ring
      _ ≤ 1 / 1000 / q * q := mul_le_mul_of_nonneg_left (by linarith) hJ0.le
      _ = 1 / 1000 := hJq
  · calc 8 * (1 / 1000 / q) * Cstar * e = 1 / 1000 / q * (8 * (Cstar * e)) := by ring
      _ ≤ 1 / 1000 / q * q := mul_le_mul_of_nonneg_left (by linarith) hJ0.le
      _ = 1 / 1000 := hJq

/-- The bound for the second moments in terms of the number of sites. Here `l` is the number of
local terms, and `E` is the constant in the bound for one local term. -/
theorem moment_constant_le {l D N E E' c r x : ℝ} (hl : 0 ≤ l) (hE : 0 ≤ E) (hEE' : E ≤ E')
    (hc : 0 ≤ c) (h : l ≤ D * N) :
    (l * Real.sqrt (E * (c * Real.exp (-r * x)))) ^ 2 ≤
      (D * Real.sqrt (E' * c) * N * Real.exp (-(r / 2) * x)) ^ 2 := by
  have hs : Real.sqrt (E * (c * Real.exp (-r * x))) =
      Real.sqrt (E * c) * Real.exp (-(r / 2) * x) := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hE hc),
      show -r * x = -(r / 2) * x + -(r / 2) * x by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hs' : Real.sqrt (E * c) ≤ Real.sqrt (E' * c) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hEE' hc)
  rw [hs]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc l * (Real.sqrt (E * c) * Real.exp (-(r / 2) * x))
      ≤ (D * N) * (Real.sqrt (E' * c) * Real.exp (-(r / 2) * x)) :=
        mul_le_mul h (mul_le_mul_of_nonneg_right hs' (Real.exp_pos _).le) (by positivity)
          (hl.trans h)
    _ = _ := by ring

/-! ## The decoded observables -/

/-- The decoded observables `X_dec`, `Z_dec` and `X_dec Z_dec` are contractions. They commute with
the unperturbed Hamiltonian and with all checks, and they commute with the local term `ℓ` on every
syndrome `s` for which neither `s` nor `s ∆ mask ℓ` is in the set `Bad`. -/
theorem decoded_facts [K : LocalCleaners] {k R D : ℕ} {b Λ : Type} [Fintype b] [DecidableEq b]
    [Fintype Λ] (L : LabelFamily (sideLength k) qCodeBDL Λ R D)
    (M : SyndromeModel (Spins k × b) (Check k) Λ (PauliChain k)) (hL : M.toSyndromeData = L.data)
    (hP : ∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) {Bad : Finset (Finset (Check k))}
    (hsign : ∀ (x : Site k) (g : PauliChain k), (∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R) →
      ∀ s, Realizable (flipSet k) s → s ∉ Bad → s ∆ flipSet k g ∉ Bad →
        signX k (s ∆ flipSet k g) * signX k s = pauliSign g (logicalX k) ∧
        signZ k (s ∆ flipSet k g) * signZ k s = pauliSign g (logicalZ k)) :
    (let X := Xdec K k ⊗ₖ (1 : Matrix b b ℂ)
     let Z := Zdec K k ⊗ₖ (1 : Matrix b b ℂ)
     ∀ A ∈ ({X, Z, X * Z} : Set (Matrix (Spins k × b) (Spins k × b) ℂ)),
      ‖A‖ ≤ 1 ∧ (M.H0 + M.K) * A = A * (M.H0 + M.K) ∧ (∀ s, A * M.P s = M.P s * A) ∧
        ∀ ℓ s, ¬ (s ∈ Bad ∨ s ∆ M.mask ℓ ∈ Bad) → (M.V ℓ * A - A * M.V ℓ) * M.P s = 0) := by
  intro X Z
  have hmask : ∀ ℓ, M.mask ℓ = flipSet k (L.chain ℓ) := fun ℓ => by rw [hL]; rfl
  have hsyn : ∀ g, M.syn g = flipSet k g := fun g => by rw [hL]; rfl
  have hsgn : ∀ g ℓ, M.sgn g ℓ = pauliSign (L.chain ℓ) g := fun g ℓ => by rw [hL]; rfl
  have hX : X = M.decoded (logicalX k) (signX k) := Xdec_kronecker_one M hP hU
  have hZ : Z = M.decoded (logicalZ k) (signZ k) := Zdec_kronecker_one M hP hU
  have hgX : M.syn (logicalX k) = ∅ := by rw [hsyn, flipSet_logicalX]
  have hgZ : M.syn (logicalZ k) = ∅ := by rw [hsyn, flipSet_logicalZ]
  have hXH : (M.H0 + M.K) * X = X * (M.H0 + M.K) := by rw [hX]; exact M.decoded_comm_H0_add_K hgX _
  have hZH : (M.H0 + M.K) * Z = Z * (M.H0 + M.K) := by rw [hZ]; exact M.decoded_comm_H0_add_K hgZ _
  have hXP : ∀ s, X * M.P s = M.P s * X := fun s => by rw [hX]; exact M.commute_decoded_P hgX _ s
  have hZP : ∀ s, Z * M.P s = M.P s * Z := fun s => by rw [hZ]; exact M.commute_decoded_P hgZ _ s
  have hX1 : ‖X‖ ≤ 1 := by
    refine norm_le_one_of_mul_self ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (Xdec_isHermitian K k).eq]
    · rw [← kronecker_one_mul, Xdec_mul_self, Matrix.one_kronecker_one]
  have hZ1 : ‖Z‖ ≤ 1 := by
    refine norm_le_one_of_mul_self ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (Zdec_isHermitian K k).eq]
    · rw [← kronecker_one_mul, Zdec_mul_self, Matrix.one_kronecker_one]
  have hsignℓ : ∀ ℓ s, M.P s ≠ 0 → ¬ (s ∈ Bad ∨ s ∆ M.mask ℓ ∈ Bad) →
      signX k (s ∆ M.mask ℓ) * signX k s = M.sgn (logicalX k) ℓ ∧
        signZ k (s ∆ M.mask ℓ) * signZ k s = M.sgn (logicalZ k) ℓ := by
    intro ℓ s hs hb
    rw [not_or] at hb
    rw [hsgn, hsgn, hmask]
    rw [hmask] at hb
    refine hsign (L.corner ℓ) (L.chain ℓ) (L.supported ℓ) s ?_ hb.1 hb.2
    obtain ⟨g, hg⟩ := M.P_realizable s hs
    exact ⟨g, by rw [← hsyn, hg]⟩
  have hSX : ∀ ℓ s, ¬ (s ∈ Bad ∨ s ∆ M.mask ℓ ∈ Bad) → (M.V ℓ * X - X * M.V ℓ) * M.P s = 0 := by
    intro ℓ s hs
    rw [hX]
    exact M.comm_decoded_mul_P (signX_eq k) fun h0 => (hsignℓ ℓ s h0 hs).1
  have hSZ : ∀ ℓ s, ¬ (s ∈ Bad ∨ s ∆ M.mask ℓ ∈ Bad) → (M.V ℓ * Z - Z * M.V ℓ) * M.P s = 0 := by
    intro ℓ s hs
    rw [hZ]
    exact M.comm_decoded_mul_P (signZ_eq k) fun h0 => (hsignℓ ℓ s h0 hs).2
  rintro A (rfl | rfl | rfl)
  · exact ⟨hX1, hXH, hXP, hSX⟩
  · exact ⟨hZ1, hZH, hZP, hSZ⟩
  · refine ⟨?_, ?_, fun s => ?_, fun ℓ s hs => ?_⟩
    · calc ‖X * Z‖ ≤ ‖X‖ * ‖Z‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hX1 hZ1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [← mul_assoc, hXH, mul_assoc, hZH, mul_assoc]
    · rw [mul_assoc, hZP, ← mul_assoc, hXP, mul_assoc]
    · have h1 : M.V ℓ * (X * Z) - (X * Z) * M.V ℓ =
          (M.V ℓ * X - X * M.V ℓ) * Z + X * (M.V ℓ * Z - Z * M.V ℓ) := by
        noncomm_ring
      rw [h1, add_mul, mul_assoc _ Z, hZP, ← mul_assoc, hSX ℓ s hs, mul_assoc X, hSZ ℓ s hs,
        zero_mul, mul_zero, add_zero]

/-! ## The second moments of the commutators -/

open Classical in
/-- For small local terms and fields, the second moments of the commutators of the Hamiltonian with
the decoded observables are exponentially small in `w`, at every inverse temperature `T ≤ β < ∞`.
The bound does not depend on the modes. -/
theorem moments_le [K : LocalCleaners] {k R D deg h : ℕ} {J Cstar Cr T r₀ M₂ : ℝ}
    {b Λ₁ κ r O : Type} [Fintype b] [DecidableEq b] [Nonempty b] [Fintype Λ₁] [Fintype κ]
    [Fintype r] [Fintype O] [DecidableEq O] [Nonempty O]
    (L : LabelFamily (sideLength k) qCodeBDL (Λ₁ ⊕ κ) R D)
    (M : SyndromeModel (Spins k × b) (Check k) (Λ₁ ⊕ κ) (PauliChain k))
    (hL : M.toSyndromeData = L.data)
    (hP : ∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) (F : ModeSystem r O) (u : κ → r → ℝ)
    (hJ : 0 ≤ J) (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J) (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1)
    (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J) (hM₂ : 0 ≤ M₂)
    (huM : ∀ j, ∑ s, u j s ^ 2 ≤ M₂) (hh : ∀ ℓ, (L.data.mask ℓ).card ≤ h)
    (hd : ∀ j, (Finset.univ.filter fun ℓ => j ∈ L.data.mask ℓ).card ≤ deg) (hT : 0 < T)
    (hκJ : 16 * J * deg * Real.exp (4 * h * T) ≤ 1 / 1000)
    (hCJ : 8 * J * Cstar * Real.exp (4 * h * T) ≤ 1 / 1000)
    (hG : L.data.GaugeBound T (499 / 500) Cstar) (hCr : 0 ≤ Cr)
    {Bad : Finset (Finset (Check k))}
    (hBad : ∀ (x : Site k) (g : PauliChain k), (∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R) →
      (∀ s, Realizable (flipSet k) s → s ∉ Bad → s ∆ flipSet k g ∉ Bad →
        signX k (s ∆ flipSet k g) * signX k s = pauliSign g (logicalX k) ∧
        signZ k (s ∆ flipSet k g) * signZ k s = pauliSign g (logicalZ k)) ∧
      ∀ μ, Admissible (flipSet k) T (499 / 500) μ →
        ∑ s with (s ∈ Bad ∨ s ∆ flipSet k g ∈ Bad), μ s ≤ Cr * Real.exp (-r₀ * w k))
    {β : ℝ} (hβ : T ≤ β) :
    (let X := Xdec K k ⊗ₖ (1 : Matrix b b ℂ)
     let Z := Zdec K k ⊗ₖ (1 : Matrix b b ℂ)
     let H := (M.withFields F u).H
     ∀ A₀ ∈ ({X, Z, X * Z} : Set (Matrix (Spins k × b) (Spins k × b) ℂ)),
      let A := A₀ ⊗ₖ (1 : Matrix O O ℂ)
      (Matrix.trace (gibbs H (ENNReal.ofReal β) * ((H * A - A * H)ᴴ * (H * A - A * H)))).re ≤
        (D * Real.sqrt ((4 * J ^ 2 + 4 * (M₂ + 2 * J / T) + 16 * J ^ 2 * Real.exp (4 * h * T)) *
          Cr) * siteCount k * Real.exp (-(r₀ / 2) * w k)) ^ 2) := by
  intro X Z H A₀ hA₀ A
  have hθ : (1 : ℝ) - 1 / 1000 - 1 / 1000 = 499 / 500 := by norm_num
  have hmask : ∀ ℓ, M.mask ℓ = flipSet k (L.chain ℓ) := fun ℓ => by rw [hL]; rfl
  have hsyn : M.syn = flipSet k := by rw [hL]; rfl
  have hh' : ∀ ℓ, (M.mask ℓ).card ≤ h := by rw [hL]; exact hh
  have hd' : ∀ j, (Finset.univ.filter fun ℓ => j ∈ M.mask ℓ).card ≤ deg := by
    rw [hL]
    exact fun j => by convert hd j
  have hG' : M.GaugeBound T (1 - 1 / 1000 - 1 / 1000) Cstar := by rw [hθ, hL]; exact hG
  have hcomp := partition_scale_withFields_le M F u (a := 1 / 1000) (κ := 1 / 1000) hJ
    (by norm_num) (by norm_num) hT hβ hV hW hu hh' (fun j => by convert hd' j) hκJ hCJ hG'
  obtain ⟨hA1, hAH, hAP, hAV⟩ :=
    decoded_facts L M hL hP hU (Bad := Bad) (fun x g hg => (hBad x g hg).1) A₀ hA₀
  have hmain := withFields_second_moment_le M F u (a := 1 / 1000) (κ := 1 / 1000) hJ
    (by norm_num) (by norm_num) hT hβ hV hW hu hh' (fun j => by convert hd' j) hκJ hcomp hA1 hAH
    hAP (fun ℓ => Finset.univ.filter fun s => s ∈ Bad ∨ s ∆ M.mask ℓ ∈ Bad)
    (fun ℓ s hs => hAV ℓ s (by simpa using hs)) (q := Cr * Real.exp (-r₀ * w k)) hM₂
    (fun μ hμ ℓ => by
      rw [hθ, hsyn] at hμ
      rw [hmask]
      exact (hBad (L.corner ℓ) (L.chain ℓ) (L.supported ℓ)).2 μ hμ) huM
  have hβ0 : 0 < β := hT.trans_le hβ
  refine hmain.trans (moment_constant_le (Nat.cast_nonneg _) (by positivity) ?_ hCr
    (by exact_mod_cast card_labels_le L))
  gcongr

/-! ## The storage channel -/

/-- The identification of the total space with `A ⊗ (G ⊗ B ⊗ ℂ^O)` is given by the factorization of
the spin space in two steps. -/
theorem frameWith_eq {K : LocalCleaners} {k : ℕ} {G b O : Type} [Fintype G] [DecidableEq G]
    [DecidableEq b] [DecidableEq O] (fac : LogicalFactorization K k G) :
    fac.frameWith b O = assocFrame O (assocFrame b fac.W) := rfl

/-- The storage error for the Hamiltonian with a cutoff, in terms of the second moments of its
commutators with the decoded observables. -/
theorem diamondNorm_cutoffChannel_le {K : LocalCleaners} {k : ℕ} {G b ι κ r : Type} [Fintype G]
    [DecidableEq G] [Fintype b] [DecidableEq b] [Nonempty b] [Fintype ι] [Fintype κ] [Fintype r]
    [DecidableEq r] {R d₀ : ℕ} (fac : LogicalFactorization K k G)
    (c : FieldCoupling k b ι κ r R d₀) (d : ℕ) (hH : (c.cutoffHamiltonian d).IsHermitian)
    (β : ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : let X := Xdec K k ⊗ₖ (1 : Matrix b b ℂ)
      let Z := Zdec K k ⊗ₖ (1 : Matrix b b ℂ)
      let H := c.cutoffHamiltonian d
      ∀ A₀ ∈ ({X, Z, X * Z} : Set (Matrix (Spins k × b) (Spins k × b) ℂ)),
        let A := A₀ ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ)
        (Matrix.trace (gibbs H β * ((H * A - A * H)ᴴ * (H * A - A * H)))).re ≤ δ ^ 2) (t : ℝ) :
    diamondNorm (cutoffChannel fac c d β t - LinearMap.id) ≤ min 2 (32 * |t| * δ) := by
  rw [cutoffChannel, frameWith_eq]
  refine diamondNorm_swapEvolveRead_sub_id_le
    (assocFrame_isometry (assocFrame_isometry fac.isometry))
    (assocFrame_coisometry (assocFrame_coisometry fac.coisometry))
    (assocFrame_conj _ (assocFrame_conj fac.W fac.Xdec_eq))
    (assocFrame_conj _ (assocFrame_conj fac.W fac.Zdec_eq)) hH (gibbs_posSemidef hH β)
    (trace_gibbs hH β) (gibbs_mul_comm hH β) hδ (h _ (by simp)) (h _ (by simp)) ?_ t
  rw [← kronecker_one_mul]
  exact h _ (by simp)

end FieldStorage

/-- The storage bound of Theorem 3 of the note for the Hamiltonian with a cutoff. The constants do
not depend on the cutoff `d`. The coupling constant `Jstar` and the size `k₀` do not depend on the
bound `M₀` for the squares of the amplitudes either. -/
theorem exists_cutoffChannel_bound (K : LocalCleaners) (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ k₀ : ℕ, ∀ M₀ : ℝ, ∃ C : ℝ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization K k G)
        (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
        (ι κ r : Type) [Fintype ι] [Fintype κ] [Fintype r] [DecidableEq r]
        (c : FieldCoupling k b ι κ r R d₀),
        (∀ i, ‖c.V i‖ ≤ Jstar) → (∀ i, ∑ j, ∑ s, |c.u i s * c.u j s| / c.ω s ≤ Jstar) →
        (∀ i, ∑ s, c.u i s ^ 2 ≤ M₀) →
      ∀ (d : ℕ) (β : ℝ), 750 ≤ β → ∀ t : ℝ,
        diamondNorm (cutoffChannel fac c d (ENNReal.ofReal β) t - LinearMap.id) ≤
          min 2 (C * siteCount k * |t| * Real.exp (-10 * w k)) := by
  set D := labelBound R d₀ + d₀
  obtain ⟨h, hh⟩ := exists_flipSet_card_le R
  obtain ⟨deg, hdeg⟩ := exists_card_mask_le R D
  obtain ⟨Cstar, hCstar, k₁, hG⟩ := exists_gaugeBound R D
  obtain ⟨Cr, hCr, k₂, hrare⟩ := exists_rare_event R (T := 750) (r := 22) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨J, hJ, hκJ, hCJ⟩ := FieldStorage.exists_coupling_constant deg h 750 hCstar
  refine ⟨J, hJ, max k₁ k₂, fun M₀ => ?_⟩
  set E := 4 * J ^ 2 + 4 * (max M₀ 0 + 2 * J / 750) + 16 * J ^ 2 * Real.exp (4 * h * 750)
  refine ⟨32 * (D * Real.sqrt (E * Cr)), ?_⟩
  intro k hk G _ _ fac b _ _ _ ι κ r _ _ _ _ c hV hu huM d β hβ t
  obtain ⟨Λ₁, _, L, M, hL, hP, hU, hMV, hMW, hMH⟩ :=
    FieldCouplingModel.exists_fieldCouplingModel c
  obtain ⟨Bad, hBad⟩ := hrare k ((le_max_right _ _).trans hk)
  have hH : (c.cutoffHamiltonian d).IsHermitian := by
    rw [← hMH d]
    exact SyndromeModel.total_isHermitian _
  have hmom := FieldStorage.moments_le L M hL hP hU (tentModes d c.ω c.ω_pos) c.u hJ.le
    (hMV J hV) hMW (fun j => by rw [Finset.sum_comm]; exact hu j) (le_max_right M₀ 0)
    (fun j => (huM j).trans (le_max_left _ _))
    (fun ℓ => hh k (L.corner ℓ) (L.chain ℓ) (L.supported ℓ)) (hdeg k _ L) (by norm_num) hκJ hCJ
    (hG k ((le_max_left _ _).trans hk) _ L) hCr hBad hβ
  rw [hMH d] at hmom
  refine (FieldStorage.diamondNorm_cutoffChannel_le fac c d hH _ (by positivity) hmom t).trans
    (min_le_min_left _ ?_)
  have hw : 0 ≤ w k := by unfold w; positivity
  have hexp : Real.exp (-(22 / 2) * w k) ≤ Real.exp (-10 * w k) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc 32 * |t| * (D * Real.sqrt (E * Cr) * siteCount k * Real.exp (-(22 / 2) * w k))
      = 32 * (D * Real.sqrt (E * Cr)) * siteCount k * |t| * Real.exp (-(22 / 2) * w k) := by ring
    _ ≤ 32 * (D * Real.sqrt (E * Cr)) * siteCount k * |t| * Real.exp (-10 * w k) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

end SharedBath
