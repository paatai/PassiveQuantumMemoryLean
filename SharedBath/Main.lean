import SharedBath.CouplingModel
import SharedBath.DecodedObservables
import SharedBath.Diamond
import SharedBath.Gauge
import SharedBath.HaydenCleaners
import SharedBath.RareEvent
import SharedBath.Storage
import SharedBath.Window

/-!
# Uniform storage with a shared bath

This file proves Theorem 1 of the note, `SharedBath.uniform_storage`.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff ENNReal ComplexOrder Matrix.Norms.L2Operator
open WeldedHierarchy WeldedHierarchy.BDLDecoder

/-! ## The window bound for the joint Gibbs state -/

/-- The Gibbs weight `e^{-βH}` is positive semidefinite. -/
theorem exp_posSemidef {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (β : ℝ) : (NormedSpace.exp (-(β : ℂ) • H)).PosSemidef := by
  have hB : (NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H)).IsHermitian := by
    refine Matrix.IsHermitian.exp ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, star_neg, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : NormedSpace.exp (-(β : ℂ) • H) = (NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H))ᴴ *
      NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H) := by
    rw [hB.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2
    push_cast
    ring
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- If the local terms are small, the syndrome distribution of the Gibbs state at any inverse
temperature `β ≥ T` is admissible. -/
theorem admissible_gibbs {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype I] [DecidableEq I] [Fintype Λ] (M : SyndromeModel n I Λ Γ)
    {J Cstar T β : ℝ} {d h : ℕ} (hH : M.H.IsHermitian) (hJ : 0 ≤ J) (hT : 0 < T) (hβ : T ≤ β)
    (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ j, (Finset.univ.filter fun ℓ => j ∈ M.mask ℓ).card ≤ d)
    (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ 1 / 1000) (hCJ : 4 * J * Cstar ≤ 1 / 1000)
    (hgauge : M.GaugeBound T (499 / 500) Cstar) :
    Admissible M.syn T (499 / 500) (M.weight (gibbs M.H (ENNReal.ofReal β))) where
  nonneg s := M.weight_nonneg (gibbs_posSemidef hH _) s
  realizable s hs := M.P_realizable s fun h0 => hs (by simp [SyndromeModel.weight, h0])
  total := (M.sum_weight (trace_gibbs hH _)).le
  window g q hq := by
    have hθ : (1 : ℝ) - 1 / 1000 - 1 / 1000 = 499 / 500 := by norm_num
    have hw := M.window_bound (T := T) (β := β) (a := 1 / 1000) (κ := 1 / 1000) hJ (by norm_num)
      (by norm_num) hT hβ hV hmask hdeg hκJ hCJ (by rw [hθ]; exact hgauge) g q hq
    rw [hθ] at hw
    set E := NormedSpace.exp (-(β : ℂ) • M.H) with hE
    have hg : gibbs M.H (ENNReal.ofReal β) = E.trace⁻¹ • E := by
      rw [gibbs, gibbsWeight, ite_eq_right ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith)]
    have h1 : E.trace⁻¹ * E.trace = 1 := by
      have := trace_gibbs hH (ENNReal.ofReal β)
      rwa [hg, Matrix.trace_smul, smul_eq_mul] at this
    have h0 : E.trace ≠ 0 := right_ne_zero_of_mul_eq_one h1
    have hnn := Complex.le_def.mp (exp_posSemidef hH β).trace_nonneg
    have him : E.trace = (E.trace.re : ℂ) := Complex.ext rfl hnn.2.symm
    have hpos : 0 < E.trace.re :=
      lt_of_le_of_ne hnn.1 fun h => h0 (by rw [him, ← h, Complex.ofReal_zero])
    have hsum : ∑ s with M.syn g \ q ⊆ s, M.weight (gibbs M.H (ENNReal.ofReal β)) s =
        E.trace.re⁻¹ * (Matrix.trace (E * M.D (M.syn g \ q))).re := by
      rw [← M.weight_sector, hg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, him,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.ofReal_re]
      rfl
    rw [hsum, inv_mul_le_iff₀ hpos, mul_comm]
    exact hw

/-! ## The decoded observables on the total space -/

theorem kronecker_one_mul {l m n b : Type} [Fintype m] [Fintype b] [DecidableEq b]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (A * B) ⊗ₖ (1 : Matrix b b ℂ) = (A ⊗ₖ (1 : Matrix b b ℂ)) * (B ⊗ₖ (1 : Matrix b b ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, one_mul]

theorem sum_kronecker_one {m b σ : Type} [Fintype σ] [DecidableEq b]
    (A : σ → Matrix m m ℂ) :
    (∑ s, A s) ⊗ₖ (1 : Matrix b b ℂ) = ∑ s, A s ⊗ₖ (1 : Matrix b b ℂ) := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

section Observables

variable {k : ℕ} {b Λ : Type} [Fintype b] [DecidableEq b]
  (M : SyndromeModel (Spins k × b) (Check k) Λ (PauliChain k))

theorem Xdec_kronecker_one [K : LocalCleaners]
    (hP : ∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) :
    Xdec K k ⊗ₖ (1 : Matrix b b ℂ) = M.decoded (logicalX k) (signX k) := by
  rw [Xdec_eq_sum, SyndromeModel.decoded, hU, kronecker_one_mul, sum_kronecker_one]
  simp_rw [hP, Matrix.smul_kronecker]

theorem Zdec_kronecker_one [K : LocalCleaners]
    (hP : ∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) :
    Zdec K k ⊗ₖ (1 : Matrix b b ℂ) = M.decoded (logicalZ k) (signZ k) := by
  rw [Zdec_eq_sum, SyndromeModel.decoded, hU, kronecker_one_mul, sum_kronecker_one]
  simp_rw [hP, Matrix.smul_kronecker]

end Observables

/-- A self-adjoint matrix with square `1` is a contraction. -/
theorem norm_le_one_of_mul_self {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA.eq, hA2] at h
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
    rw [Matrix.conjTranspose_one, one_mul] at h2
    nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  nlinarith [norm_nonneg A]

theorem signX_eq [K : LocalCleaners] (k : ℕ) (s : Finset (Check k)) :
    signX k s = 1 ∨ signX k s = -1 := by
  unfold signX
  split_ifs <;> simp

theorem signZ_eq [K : LocalCleaners] (k : ℕ) (s : Finset (Check k)) :
    signZ k s = 1 ∨ signZ k s = -1 := by
  unfold signZ
  split_ifs <;> simp

/-! ## The commutator of the Hamiltonian with a decoded observable -/

open Classical in
/-- The second moments of the commutators of the Hamiltonian with `X_dec`, `Z_dec` and
`X_dec Z_dec`, in a state whose syndrome distribution is admissible. -/
theorem commutator_moments [K : LocalCleaners] {k R D : ℕ} {b Λ : Type} [Fintype b]
    [DecidableEq b] [Fintype Λ]
    (L : LabelFamily (sideLength k) qCodeBDL Λ R D)
    (M : SyndromeModel (Spins k × b) (Check k) Λ (PauliChain k)) (hL : M.toSyndromeData = L.data)
    (hP : ∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ))
    {J p : ℝ} (hJ : ∀ ℓ, ‖M.V ℓ‖ ≤ J) {ρ : Matrix (Spins k × b) (Spins k × b) ℂ}
    (hρ : ρ.PosSemidef) {Bad : Finset (Finset (Check k))}
    (hsign : ∀ (x : Site k) (g : PauliChain k), (∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R) →
      ∀ s, Realizable (flipSet k) s → s ∉ Bad → s ∆ flipSet k g ∉ Bad →
        signX k (s ∆ flipSet k g) * signX k s = pauliSign g (logicalX k) ∧
        signZ k (s ∆ flipSet k g) * signZ k s = pauliSign g (logicalZ k))
    (hbad : ∀ ℓ, ∑ s with (s ∈ Bad ∨ s ∆ M.mask ℓ ∈ Bad), M.weight ρ s ≤ p) :
    (let X := Xdec K k ⊗ₖ (1 : Matrix b b ℂ)
     let Z := Zdec K k ⊗ₖ (1 : Matrix b b ℂ)
     ∀ A ∈ ({X, Z, X * Z} : Set (Matrix (Spins k × b) (Spins k × b) ℂ)),
      (Matrix.trace (ρ * ((M.H * A - A * M.H)ᴴ * (M.H * A - A * M.H)))).re ≤
        (Fintype.card Λ * (2 * J * Real.sqrt p)) ^ 2) := by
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
  let S : Λ → Finset (Finset (Check k)) := fun ℓ =>
    Finset.univ.filter fun s => s ∈ Bad ∨ s ∆ M.mask ℓ ∈ Bad
  have hSX : ∀ ℓ, ∀ s, s ∉ S ℓ → (M.V ℓ * X - X * M.V ℓ) * M.P s = 0 := by
    intro ℓ s hs
    rw [hX]
    refine M.comm_decoded_mul_P (signX_eq k) fun h0 => (hsignℓ ℓ s h0 ?_).1
    simpa [S] using hs
  have hSZ : ∀ ℓ, ∀ s, s ∉ S ℓ → (M.V ℓ * Z - Z * M.V ℓ) * M.P s = 0 := by
    intro ℓ s hs
    rw [hZ]
    refine M.comm_decoded_mul_P (signZ_eq k) fun h0 => (hsignℓ ℓ s h0 ?_).2
    simpa [S] using hs
  have hSXZ : ∀ ℓ, ∀ s, s ∉ S ℓ → (M.V ℓ * (X * Z) - (X * Z) * M.V ℓ) * M.P s = 0 := by
    intro ℓ s hs
    have h1 : M.V ℓ * (X * Z) - (X * Z) * M.V ℓ =
        (M.V ℓ * X - X * M.V ℓ) * Z + X * (M.V ℓ * Z - Z * M.V ℓ) := by
      noncomm_ring
    have h2 : Z * M.P s = M.P s * Z := by rw [hZ]; exact M.commute_decoded_P hgZ _ s
    rw [h1, add_mul, mul_assoc _ Z, h2, ← mul_assoc, hSX ℓ s hs, mul_assoc X, hSZ ℓ s hs, zero_mul,
      mul_zero, add_zero]
  have hbad' : ∀ ℓ, ∑ s ∈ S ℓ, M.weight ρ s ≤ p := hbad
  rintro A (rfl | rfl | rfl)
  · exact M.second_moment_le hρ hXH hX1 hSX hJ hbad'
  · exact M.second_moment_le hρ hZH hZ1 hSZ hJ hbad'
  · refine M.second_moment_le hρ ?_ ?_ hSXZ hJ hbad'
    · rw [← mul_assoc, hXH, mul_assoc, hZH, mul_assoc]
    · calc ‖X * Z‖ ≤ ‖X‖ * ‖Z‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hX1 hZ1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- The number of Pauli components is at most a constant times the number of sites. -/
theorem card_labels_le {k R D : ℕ} {Λ : Type} [Fintype Λ]
    (L : LabelFamily (sideLength k) qCodeBDL Λ R D) : Fintype.card Λ ≤ D * siteCount k := by
  have h1 : Fintype.card Λ = ∑ x : Site k, (Finset.univ.filter fun ℓ => L.corner ℓ = x).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have h2 : Fintype.card (Site k) = siteCount k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rfl
  calc Fintype.card Λ ≤ ∑ _x : Site k, D := by
        rw [h1]
        exact Finset.sum_le_sum fun x _ => L.multiplicity x
    _ = D * siteCount k := by
        rw [Finset.sum_const, Finset.card_univ, h2, smul_eq_mul, mul_comm]

/-! ## The identification of the total space with `A ⊗ (G ⊗ B)` -/

section Frame

variable {n G b : Type} [Fintype n] [DecidableEq n] [Fintype G] [DecidableEq G] [Fintype b]
  [DecidableEq b]

/-- The identification of `ℂⁿ ⊗ B` with `A ⊗ (G ⊗ B)` given by `W : A ⊗ G → ℂⁿ`. -/
def assocFrame (b : Type) [DecidableEq b] (W : Matrix n (Fin 2 × G) ℂ) :
    Matrix (n × b) (Fin 2 × (G × b)) ℂ :=
  (W ⊗ₖ (1 : Matrix b b ℂ)).submatrix id (Equiv.prodAssoc (Fin 2) G b).symm

omit [DecidableEq n] [Fintype G] in
/-- An operator that acts as `p ⊗ 1` on `A ⊗ G` acts as `p ⊗ 1` on `A ⊗ (G ⊗ B)`. -/
theorem assocFrame_conj (W : Matrix n (Fin 2 × G) ℂ) {A : Matrix n n ℂ}
    {p : Matrix (Fin 2) (Fin 2) ℂ} (h : Wᴴ * A * W = p ⊗ₖ (1 : Matrix G G ℂ)) :
    (assocFrame b W)ᴴ * (A ⊗ₖ (1 : Matrix b b ℂ)) * assocFrame b W =
      p ⊗ₖ (1 : Matrix (G × b) (G × b) ℂ) := by
  have h1 : A ⊗ₖ (1 : Matrix b b ℂ) = (A ⊗ₖ (1 : Matrix b b ℂ)).submatrix id id := rfl
  have h2 : (assocFrame b W)ᴴ * (A ⊗ₖ (1 : Matrix b b ℂ)) * assocFrame b W =
      ((Wᴴ * A * W) ⊗ₖ (1 : Matrix b b ℂ)).submatrix (Equiv.prodAssoc (Fin 2) G b).symm
        (Equiv.prodAssoc (Fin 2) G b).symm := by
    rw [assocFrame, Matrix.conjTranspose_submatrix, h1,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← kronecker_one_mul, ← kronecker_one_mul]
  rw [h2, h, ← Matrix.one_kronecker_one (m := G) (n := b), ← Matrix.kronecker_assoc]
  rfl

omit [Fintype G] in
theorem assocFrame_isometry {W : Matrix n (Fin 2 × G) ℂ} (h : Wᴴ * W = 1) :
    (assocFrame b W)ᴴ * assocFrame b W = 1 := by
  have h1 := assocFrame_conj (b := b) W (A := 1) (p := 1)
    (by rw [Matrix.mul_one, h, Matrix.one_kronecker_one])
  rwa [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_kronecker_one] at h1

omit [Fintype n] [DecidableEq G] in
theorem assocFrame_coisometry {W : Matrix n (Fin 2 × G) ℂ} (h : W * Wᴴ = 1) :
    assocFrame b W * (assocFrame b W)ᴴ = 1 := by
  rw [assocFrame, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _), Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← kronecker_one_mul, h, Matrix.one_kronecker_one]
  rfl

end Frame

theorem LogicalFactorization.frame_eq {K : LocalCleaners} {k : ℕ} {G b : Type} [Fintype G]
    [DecidableEq G] [DecidableEq b] (fac : LogicalFactorization K k G) :
    fac.frame = assocFrame b fac.W := rfl

/-! ## The storage error of one coupling -/

/-- The storage error in terms of the second moments of the commutators of the Hamiltonian with the
decoded observables. -/
theorem diamondNorm_storageChannel_le {K : LocalCleaners} {k : ℕ} {G b ι : Type} [Fintype G]
    [DecidableEq G] [Fintype b] [DecidableEq b] [Nonempty b] [Fintype ι] {R d₀ : ℕ}
    (fac : LogicalFactorization K k G) (c : Coupling k b ι R d₀) (hH : c.hamiltonian.IsHermitian)
    (β : ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : let X := Xdec K k ⊗ₖ (1 : Matrix b b ℂ)
      let Z := Zdec K k ⊗ₖ (1 : Matrix b b ℂ)
      ∀ A ∈ ({X, Z, X * Z} : Set (Matrix (Spins k × b) (Spins k × b) ℂ)),
        (Matrix.trace (gibbs c.hamiltonian β * ((c.hamiltonian * A - A * c.hamiltonian)ᴴ *
          (c.hamiltonian * A - A * c.hamiltonian)))).re ≤ δ ^ 2) (t : ℝ) :
    diamondNorm (storageChannel fac c β t - LinearMap.id) ≤ min 2 (32 * |t| * δ) := by
  rw [storageChannel, fac.frame_eq]
  exact diamondNorm_swapEvolveRead_sub_id_le (assocFrame_isometry fac.isometry)
    (assocFrame_coisometry fac.coisometry) (assocFrame_conj fac.W fac.Xdec_eq)
    (assocFrame_conj fac.W fac.Zdec_eq) hH (gibbs_posSemidef hH β) (trace_gibbs hH β)
    (gibbs_mul_comm hH β) hδ (h _ (by simp)) (h _ (by simp)) (h _ (by simp)) t

/-- A bound on the expectation of an operator that holds in the Gibbs states of finite inverse
temperature `β ≥ T` also holds at `β = ∞`. -/
theorem expectation_le_of_finite {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {H B : Matrix n n ℂ} (hH : H.IsHermitian) {T r : ℝ}
    (h : ∀ β : ℝ, T ≤ β → (Matrix.trace (gibbs H (ENNReal.ofReal β) * B)).re ≤ r)
    {β : ℝ≥0∞} (hβ : ENNReal.ofReal T ≤ β) : (Matrix.trace (gibbs H β * B)).re ≤ r := by
  by_cases hβtop : β = ∞
  · subst hβtop
    have hcont : Continuous fun ρ : Matrix n n ℂ => (Matrix.trace (ρ * B)).re :=
      Complex.continuous_re.comp
        (Continuous.matrix_trace (continuous_id.matrix_mul continuous_const))
    refine le_of_tendsto ((hcont.tendsto _).comp (tendsto_gibbs_top hH)) ?_
    filter_upwards [Filter.eventually_ge_atTop T] with β hβ
    exact h β hβ
  · have h2 : T ≤ β.toReal := (ENNReal.ofReal_le_iff_le_toReal hβtop).mp hβ
    have h1 := h β.toReal h2
    rwa [ENNReal.ofReal_toReal hβtop] at h1

/-- The coupling constant of the theorem. -/
theorem exists_coupling_constant (d h : ℕ) (T : ℝ) {Cstar : ℝ} (hCstar : 0 ≤ Cstar) :
    ∃ J : ℝ, 0 < J ∧ 8 * J * d * Real.exp (2 * h * T) ≤ 1 / 1000 ∧ 4 * J * Cstar ≤ 1 / 1000 := by
  set e := Real.exp (2 * h * T) with he
  have he0 : 0 < e := Real.exp_pos _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hde : 0 ≤ (d : ℝ) * e := mul_nonneg hd0 he0.le
  set q : ℝ := 8 * d * e + 4 * Cstar + 1 with hq
  have hq0 : 0 < q := by linarith
  have hJ0 : 0 < 1 / 1000 / q := by positivity
  have hJq : 1 / 1000 / q * q = 1 / 1000 := by field_simp
  refine ⟨1 / 1000 / q, hJ0, ?_, ?_⟩
  · calc 8 * (1 / 1000 / q) * d * e = 1 / 1000 / q * (8 * d * e) := by ring
      _ ≤ 1 / 1000 / q * q := mul_le_mul_of_nonneg_left (by linarith) hJ0.le
      _ = 1 / 1000 := hJq
  · calc 4 * (1 / 1000 / q) * Cstar = 1 / 1000 / q * (4 * Cstar) := by ring
      _ ≤ 1 / 1000 / q * q := mul_le_mul_of_nonneg_left (by linarith) hJ0.le
      _ = 1 / 1000 := hJq

theorem moment_constant_le {l D N J c r x : ℝ} (hl : 0 ≤ l) (hJ : 0 ≤ J) (hc : 0 ≤ c)
    (h : l ≤ D * N) :
    (l * (2 * J * Real.sqrt (c * Real.exp (-r * x)))) ^ 2 ≤
      (D * (2 * J * Real.sqrt c) * N * Real.exp (-(r / 2) * x)) ^ 2 := by
  have hs : Real.sqrt (c * Real.exp (-r * x)) = Real.sqrt c * Real.exp (-(r / 2) * x) := by
    rw [Real.sqrt_mul hc, show -r * x = -(r / 2) * x + -(r / 2) * x by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [hs]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc l * (2 * J * (Real.sqrt c * Real.exp (-(r / 2) * x)))
      ≤ (D * N) * (2 * J * (Real.sqrt c * Real.exp (-(r / 2) * x))) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

open Classical in
/-- For small local terms, the second moments of the commutators of the Hamiltonian with the decoded
observables are exponentially small in `w`, at every inverse temperature `T ≤ β < ∞`. -/
theorem moments_le_finite [K : LocalCleaners] {k R D d h : ℕ} {J Cstar Cr T r : ℝ} {b Λ : Type}
    [Fintype b] [DecidableEq b]
    [Nonempty b] [Fintype Λ] (L : LabelFamily (sideLength k) qCodeBDL Λ R D)
    (M : SyndromeModel (Spins k × b) (Check k) Λ (PauliChain k)) (hL : M.toSyndromeData = L.data)
    (hP : ∀ s, M.P s = Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix b b ℂ))
    (hU : ∀ g, M.U g = pauli g ⊗ₖ (1 : Matrix b b ℂ)) (hJ : 0 ≤ J) (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J)
    (hh : ∀ ℓ, (L.data.mask ℓ).card ≤ h)
    (hd : ∀ j, (Finset.univ.filter fun ℓ => j ∈ L.data.mask ℓ).card ≤ d)
    (hT : 0 < T)
    (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ 1 / 1000) (hCJ : 4 * J * Cstar ≤ 1 / 1000)
    (hG : L.data.GaugeBound T (499 / 500) Cstar) (hCr : 0 ≤ Cr)
    {Bad : Finset (Finset (Check k))}
    (hBad : ∀ (x : Site k) (g : PauliChain k), (∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R) →
      (∀ s, Realizable (flipSet k) s → s ∉ Bad → s ∆ flipSet k g ∉ Bad →
        signX k (s ∆ flipSet k g) * signX k s = pauliSign g (logicalX k) ∧
        signZ k (s ∆ flipSet k g) * signZ k s = pauliSign g (logicalZ k)) ∧
      ∀ μ, Admissible (flipSet k) T (499 / 500) μ →
        ∑ s with (s ∈ Bad ∨ s ∆ flipSet k g ∈ Bad), μ s ≤ Cr * Real.exp (-r * w k))
    {β : ℝ} (hβ : T ≤ β) :
    (let X := Xdec K k ⊗ₖ (1 : Matrix b b ℂ)
     let Z := Zdec K k ⊗ₖ (1 : Matrix b b ℂ)
     ∀ A ∈ ({X, Z, X * Z} : Set (Matrix (Spins k × b) (Spins k × b) ℂ)),
      (Matrix.trace (gibbs M.H (ENNReal.ofReal β) *
        ((M.H * A - A * M.H)ᴴ * (M.H * A - A * M.H)))).re ≤
          (D * (2 * J * Real.sqrt Cr) * siteCount k * Real.exp (-(r / 2) * w k)) ^ 2) := by
  intro X Z A hA
  have hH : M.H.IsHermitian := M.total_isHermitian
  have hadm : Admissible L.data.syn T (499 / 500) (M.weight (gibbs M.H (ENNReal.ofReal β))) := by
    rw [← hL] at hh hd hG ⊢
    exact admissible_gibbs M hH hJ hT hβ hV hh (fun j => by convert hd j) hκJ hCJ hG
  have hmask : ∀ ℓ, M.mask ℓ = flipSet k (L.chain ℓ) := fun ℓ => by rw [hL]; rfl
  refine (commutator_moments L M hL hP hU hV (gibbs_posSemidef hH (ENNReal.ofReal β))
    (Bad := Bad) (p := Cr * Real.exp (-r * w k)) (fun x g hg => (hBad x g hg).1)
    (fun ℓ => ?_) A hA).trans (moment_constant_le (Nat.cast_nonneg _) hJ hCr ?_)
  · rw [hmask]
    exact (hBad (L.corner ℓ) (L.chain ℓ) (L.supported ℓ)).2 _ hadm
  · exact_mod_cast card_labels_le L

/-- For small local terms, the second moments of the commutators of the Hamiltonian with the decoded
observables are at most `(C N exp (-(r/2) w)) ^ 2`, at every inverse temperature `T ≤ β ≤ ∞`. The
rate is `r = 22` for `T = 750`, and it can be `r = 45` for `T = 1500`. -/
theorem exists_moments_le [K : LocalCleaners] (R d₀ : ℕ) {T r : ℝ} (hT : 750 ≤ T) (hr0 : 0 ≤ r)
    (hr : r + 1453 / 2 ≤ T * (499 / 500)) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (b : Type) [Fintype b] [DecidableEq b] [Nonempty b] (ι : Type) [Fintype ι]
        (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
      c.hamiltonian.IsHermitian ∧ ∀ β : ℝ≥0∞, ENNReal.ofReal T ≤ β →
        (let X := Xdec K k ⊗ₖ (1 : Matrix b b ℂ)
         let Z := Zdec K k ⊗ₖ (1 : Matrix b b ℂ)
         ∀ A ∈ ({X, Z, X * Z} : Set (Matrix (Spins k × b) (Spins k × b) ℂ)),
          (Matrix.trace (gibbs c.hamiltonian β * ((c.hamiltonian * A - A * c.hamiltonian)ᴴ *
            (c.hamiltonian * A - A * c.hamiltonian)))).re ≤
              (C * siteCount k * Real.exp (-(r / 2) * w k)) ^ 2) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨h, hh⟩ := exists_flipSet_card_le R
  obtain ⟨d, hd⟩ := exists_card_mask_le R (labelBound R d₀)
  obtain ⟨Cstar, hCstar, k₁, hG⟩ := exists_gaugeBound R (labelBound R d₀)
  obtain ⟨Cr, hCr, k₂, hrare⟩ := exists_rare_event R hT0.le hr0 hr
  obtain ⟨J, hJ0, hκJ, hCJ⟩ := exists_coupling_constant d h T hCstar
  refine ⟨J, hJ0, labelBound R d₀ * (2 * J * Real.sqrt Cr), by positivity, max k₁ k₂, ?_⟩
  intro k hk b _ _ _ ι _ c hc
  obtain ⟨Λ, _, L, M, hL, hMH, hP, hU, hMV⟩ := exists_couplingModel c
  obtain ⟨Bad, hBad⟩ := hrare k ((le_max_right _ _).trans hk)
  have hH : M.H.IsHermitian := M.total_isHermitian
  rw [← hMH]
  refine ⟨hH, ?_⟩
  intro β hβ X Z A hA
  refine expectation_le_of_finite hH (fun β' hβ' => ?_) hβ
  exact moments_le_finite L M hL hP hU hJ0.le (hMV J hc)
    (fun ℓ => hh k (L.corner ℓ) (L.chain ℓ) (L.supported ℓ)) (hd k Λ L) hT0 hκJ hCJ
    ((hG k ((le_max_left _ _).trans hk) Λ L).mono (by norm_num) hT) hCr hBad hβ' A hA

/-! ## Uniform storage -/

/-- `N` is at most exponential in `k`, while `w` grows exponentially in `k`. -/
theorem exists_siteCount_le (C : ℝ) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → C * siteCount k ≤ Real.exp (5 * w k) := by
  set lam : ℝ := (bdlLambda : ℝ) with hlam
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact_mod_cast Nat.pos_of_ne_zero (by unfold bdlLambda; norm_num)
  set A : ℝ := |C| + 1 with hA
  have hA0 : 0 < A := by positivity
  have h1 : Filter.Tendsto (fun k : ℕ => (Real.log A + 12 * Real.log lam) * (16 / 27 : ℝ) ^ k +
      6 * Real.log lam * (k * (16 / 27 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (16 / 27 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (Real.log A + 12 * Real.log lam)
    have h3 := (tendsto_self_mul_const_pow_of_lt_one (r := (16 / 27 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (6 * Real.log lam)
    simpa using h2.add h3
  obtain ⟨k₁, hk₁⟩ :=
    Filter.eventually_atTop.mp (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 5)))
  refine ⟨k₁, fun k hk => ?_⟩
  have h4 := hk₁ k hk
  have h5 : (16 / 27 : ℝ) ^ k * w k = 1 := by
    rw [w, ← mul_pow]
    norm_num
  have hw : 0 < w k := by unfold w; positivity
  have h6 : Real.log A + (6 * k + 12) * Real.log lam ≤ 5 * w k := by
    have h7 := mul_le_mul_of_nonneg_right h4.le hw.le
    calc Real.log A + (6 * k + 12) * Real.log lam
        = ((Real.log A + 12 * Real.log lam) + 6 * Real.log lam * k) *
          ((16 / 27 : ℝ) ^ k * w k) := by rw [h5]; ring
      _ = ((Real.log A + 12 * Real.log lam) * (16 / 27 : ℝ) ^ k +
          6 * Real.log lam * (k * (16 / 27 : ℝ) ^ k)) * w k := by ring
      _ ≤ 5 * w k := h7
  have h8 : (siteCount k : ℝ) = Real.exp ((6 * k + 12) * Real.log lam) := by
    have h9 : siteCount k = bdlLambda ^ (6 * k + 12) := by
      have h10 : sideLength k = bdlLambda ^ (2 * k + 4) := sideLength_eq k
      rw [siteCount, h10, ← pow_mul]
      congr 1
      ring
    have h11 := Real.exp_nat_mul (Real.log lam) (6 * k + 12)
    rw [Real.exp_log hlam0] at h11
    rw [h9, Nat.cast_pow, ← hlam, ← h11]
    push_cast
    rfl
  calc C * siteCount k ≤ A * siteCount k := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith [le_abs_self C]
    _ = Real.exp (Real.log A + (6 * k + 12) * Real.log lam) := by
        rw [Real.exp_add, Real.exp_log hA0, h8]
    _ ≤ Real.exp (5 * w k) := Real.exp_le_exp.mpr h6

/-- Theorem 1 of the note for a decoder with arbitrary valid local cleaners `K`. The theorem
`uniform_storage` is the case in which `K` is the rule of Hayden's paper. -/
theorem uniform_storage_of_cleaners (K : LocalCleaners) (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, ∃ k₀ : ℕ,
      (∀ k : ℕ, k₀ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization K k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ,
          diamondNorm (storageChannel fac c β t - LinearMap.id) ≤
            min 2 (C * siteCount k * |t| * Real.exp (-11 * w k))) ∧
      (∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization K k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ, |t| ≤ Real.exp (4 * w k) →
          diamondNorm (storageChannel fac c β t - LinearMap.id) ≤ Real.exp (-2 * w k)) := by
  obtain ⟨J, hJ, C, hC, k₀, hmom⟩ :=
    exists_moments_le R d₀ (T := 750) (r := 22) le_rfl (by norm_num) (by norm_num)
  have hmain : ∀ k : ℕ, k₀ ≤ k →
      ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization K k G)
        (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
        (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ J) →
      ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ,
        diamondNorm (storageChannel fac c β t - LinearMap.id) ≤
          min 2 (32 * C * siteCount k * |t| * Real.exp (-11 * w k)) := by
    intro k hk G _ _ fac b _ _ _ ι _ c hc β hβ t
    obtain ⟨hH, hm⟩ := hmom k hk b ι c hc
    refine (diamondNorm_storageChannel_le fac c hH β (by positivity)
      (hm β (by simpa using hβ)) t).trans_eq ?_
    rw [show -(22 / 2 : ℝ) = -11 by norm_num]
    congr 1
    ring
  refine ⟨J, hJ, 32 * C, k₀, hmain, ?_⟩
  obtain ⟨k₁, hk₁⟩ := exists_siteCount_le (32 * C)
  refine ⟨max k₀ k₁, ?_⟩
  intro k hk G _ _ fac b _ _ _ ι _ c hc β hβ t ht
  refine ((hmain k ((le_max_left _ _).trans hk) G fac b ι c hc β hβ t).trans
    (min_le_right _ _)).trans ?_
  calc 32 * C * siteCount k * |t| * Real.exp (-11 * w k)
      ≤ Real.exp (5 * w k) * Real.exp (4 * w k) * Real.exp (-11 * w k) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul (hk₁ k ((le_max_right _ _).trans hk)) ht (abs_nonneg t)
          (Real.exp_pos _).le
    _ = Real.exp (-2 * w k) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- **Uniform storage with a shared bath** (Theorem 1 of the note).

Fix `R` and `d₀`. There are constants `Jstar > 0`, `C < ∞` and `k₀` such that for `k ≥ k₀`, for
every factorization `H_spin = A ⊗ G` in which the decoded observables are the Pauli matrices of
`A`, for every finite-dimensional bath and every coupling of range `R` and multiplicity `d₀` with
`‖V i‖ ≤ Jstar`, for every `750 ≤ β ≤ ∞` and every time `t`,
`‖N_t - id‖_⋄ ≤ min {2, C N |t| e^{-11 w}}`.
In particular the error is at most `e^{-2w}` for `|t| ≤ e^{4w}` and all sufficiently large `k`.

The decoder is Hayden's decoder, with the local cleaners `haydenCleaners`. -/
theorem uniform_storage (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, ∃ k₀ : ℕ,
      (∀ k : ℕ, k₀ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization haydenCleaners k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ,
          diamondNorm (storageChannel fac c β t - LinearMap.id) ≤
            min 2 (C * siteCount k * |t| * Real.exp (-11 * w k))) ∧
      (∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization haydenCleaners k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ, |t| ≤ Real.exp (4 * w k) →
          diamondNorm (storageChannel fac c β t - LinearMap.id) ≤ Real.exp (-2 * w k)) :=
  uniform_storage_of_cleaners haydenCleaners R d₀

end SharedBath
