import SharedBath.ClockPins
import SharedBath.TraceNorm

/-!
# Support, isometry and partial trace of syndrome dependent operators

A matrix on the spins and the bath that commutes with all Pauli operators outside a region `A` is
supported on `A` and the bath (`supportedOn_of_commute`). This file applies this criterion to the
sums `syndromeSum g B = ∑ s, (pauli g * P s) ⊗ B s`. Here `g` is a Pauli operator on the spins,
`P s` is the projection onto the space of the syndrome `s`, and `B s` is an operator on the bath
that depends on `s`.

A Pauli operator `h` moves the syndrome `s` to `s ∆ flipSet k h`. If `B` does not change under this
move, then `h` commutes with `syndromeSum g B` up to the commutation sign of `g` and `h`
(`pauli_mul_syndromeSum`). If this sign is `-1`, or if `g` flips a check, then the partial trace of
`syndromeSum g B` over the spins vanishes. If all matrices `B s` are isometries, then so is
`syndromeSum g B`.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder
open CouplingPauli CouplingChecks CouplingModel

namespace ClockCouplingSupport

/-! ## The support of a matrix that commutes with Pauli operators -/

section Commutant

variable {L q : ℕ} {b : Type} [Fintype b] [DecidableEq b]

/-- The pairing of a chain with the chain of one slot is the value of the chain at this slot. -/
theorem sum_mul_singleSlotChain (a : BoxSlot3D L q → ZMod 2) (v : Box3D L) (i : Fin q) :
    ∑ p, a p * singleSlotChain v i p = a (v, i) := by
  rw [Finset.sum_eq_single (v, i)]
  · simp [singleSlotChain]
  · intro p _ hp
    simp [singleSlotChain, hp]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The configuration that agrees with `t` on `A` and is zero elsewhere. -/
def fill (A : Finset (Box3D L)) (t : A → CodeSlotConfig q) : Conf L q :=
  fun v => if h : v ∈ A then t ⟨v, h⟩ else fun _ => false

/-- The chain of the ones of the configuration `s` outside `A`. -/
def outside (A : Finset (Box3D L)) (s : Conf L q) : BoxSlot3D L q → ZMod 2 :=
  fun p => if p.1 ∈ A then 0 else boolToZMod2 (s p.1 p.2)

/-- If `s` and `s'` agree outside `A`, then the flips at the ones of `s` outside `A` turn `s'` into
the configuration that agrees with `s'` on `A` and is zero elsewhere. -/
theorem flipCodeConfig_outside (A : Finset (Box3D L)) {s s' : Conf L q}
    (h : ∀ v, v ∉ A → s v = s' v) :
    flipCodeConfig (outside A s) s' = fill A fun v => s' v := by
  funext v i
  change xor (s' v i) (zmod2ToBool (outside A s (v, i))) = fill A (fun v => s' v) v i
  by_cases hv : v ∈ A
  · simp [outside, fill, hv, zmod2ToBool]
  · rw [outside, ite_eq_right hv, fill, dite_eq_right hv, h v hv]
    cases s' v i <;> decide

/-- A number that is multiplied by opposite signs from the left and from the right is zero. -/
theorem eq_zero_of_sign_mul {x y : Bool} (hxy : x ≠ y) {z : ℂ}
    (h : (if x then -1 else 1) * z = z * (if y then -1 else 1)) : z = 0 := by
  cases x <;> cases y <;> simp_all [self_eq_neg, neg_eq_self]

/-- A matrix that commutes with all Pauli operators outside `A` acts on the spins in `A` and on the
bath only. -/
theorem exists_local_of_commute {A : Finset (Box3D L)}
    {V : Matrix (Conf L q × b) (Conf L q × b) ℂ}
    (hV : ∀ h : Chains L q, (∀ p, p.1 ∈ A → h.1 p = 0 ∧ h.2 p = 0) → U b h * V = V * U b h) :
    ∃ V₀ : Matrix ((A → CodeSlotConfig q) × b) ((A → CodeSlotConfig q) × b) ℂ,
      ∀ (s s' : Conf L q) (β β' : b), V (s, β) (s', β') =
        if ∀ v, v ∉ A → s v = s' v then V₀ (fun v => s v, β) (fun v => s' v, β') else 0 := by
  refine ⟨fun x y => V (fill A x.1, x.2) (fill A y.1, y.2), fun s s' β β' => ?_⟩
  split_ifs with h
  · have hU := hV (0, outside A s) fun p hp => ⟨rfl, ite_eq_left hp⟩
    rw [U, pauliOp_left_zero] at hU
    have h1 := congrFun (congrFun hU (s, β)) (flipCodeConfig (outside A s) s', β')
    rw [ampl_weylPauliX_mul_apply, mul_ampl_weylPauliX_apply,
      flipCodeConfig_involutive (outside A s) s', flipCodeConfig_outside A h,
      flipCodeConfig_outside A fun _ _ => rfl] at h1
    exact h1.symm
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hU := hV (singleSlotChain v i, 0) fun p hp => by
      refine ⟨ite_eq_right fun h => hv ?_, rfl⟩
      rw [h] at hp
      exact hp
    rw [U, pauliOp_right_zero] at hU
    have h1 := congrFun (congrFun hU (s, β)) (s', β')
    rw [ampl_weylPauliZ_mul_apply, mul_ampl_weylPauliZ_apply] at h1
    have hphase : ∀ t : Conf L q, pauliPhase (singleSlotChain v i) (codeConfigBits t) =
        if t v i then -1 else 1 := by
      intro t
      have hsum : ∑ p, singleSlotChain v i p * codeConfigBits t p = boolToZMod2 (t v i) :=
        (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (sum_mul_singleSlotChain _ v i)
      rw [pauliPhase, hsum]
      cases t v i <;> simp [boolToZMod2]
    rw [hphase, hphase] at h1
    exact eq_zero_of_sign_mul hi h1

end Commutant

section Region

variable {k : ℕ} {b : Type} {A : Finset (Site k)}

/-- A matrix that commutes with all Pauli operators outside `A` is supported on `A` and the bath. -/
theorem supportedOn_of_commute [Fintype b] [DecidableEq b]
    {V : Matrix (Spins k × b) (Spins k × b) ℂ}
    (hV : ∀ h : PauliChain k, (∀ p, p.1 ∈ A → h.1 p = 0 ∧ h.2 p = 0) →
      (pauli h ⊗ₖ (1 : Matrix b b ℂ)) * V = V * (pauli h ⊗ₖ (1 : Matrix b b ℂ))) :
    SupportedOn A V := by
  refine exists_local_of_commute (L := sideLength k) (q := qCodeBDL) fun h hh => ?_
  rw [U, ampl_pauliOp]
  exact hV h hh

/-- Sums of matrices supported on `A` and the bath are supported on `A` and the bath. -/
theorem supportedOn_add {V W : Matrix (Spins k × b) (Spins k × b) ℂ} (hV : SupportedOn A V)
    (hW : SupportedOn A W) : SupportedOn A (V + W) := by
  obtain ⟨V₀, hV⟩ := hV
  obtain ⟨W₀, hW⟩ := hW
  refine ⟨V₀ + W₀, fun s s' β β' => ?_⟩
  rw [Matrix.add_apply, hV, hW]
  split_ifs
  · rfl
  · exact add_zero 0

/-- Multiples of a matrix supported on `A` and the bath are supported on `A` and the bath. -/
theorem supportedOn_smul (z : ℂ) {V : Matrix (Spins k × b) (Spins k × b) ℂ}
    (hV : SupportedOn A V) : SupportedOn A (z • V) := by
  obtain ⟨V₀, hV⟩ := hV
  refine ⟨z • V₀, fun s s' β β' => ?_⟩
  rw [Matrix.smul_apply, hV]
  split_ifs
  · rfl
  · exact smul_zero z

/-- The adjoint of a matrix supported on `A` and the bath is supported on `A` and the bath. -/
theorem supportedOn_conjTranspose {V : Matrix (Spins k × b) (Spins k × b) ℂ}
    (hV : SupportedOn A V) : SupportedOn A Vᴴ := by
  obtain ⟨V₀, hV⟩ := hV
  refine ⟨V₀ᴴ, fun s s' β β' => ?_⟩
  rw [Matrix.conjTranspose_apply, hV]
  by_cases h : ∀ v, v ∉ A → s v = s' v
  · rw [ite_eq_left h, ite_eq_left fun v hv => (h v hv).symm]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun v hv => (h' v hv).symm, star_zero]

end Region

/-! ## Counting flipped checks -/

/-- A flip of the elements of `G` adds those elements of `G` that are not in `s` and removes those
that are in `s`. -/
theorem card_symmDiff_sub_card {ι : Type*} [DecidableEq ι] (s G : Finset ι) :
    ((s ∆ G).card : ℤ) - s.card = (G \ s).card - (G ∩ s).card := by
  have h1 : (s ∆ G).card = (s \ G).card + (G \ s).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := Finset.card_sdiff_add_card_inter s G
  rw [Finset.inter_comm G s]
  omega

/-- The change of the number of elements under a flip of the elements of `G` is the same before and
after a flip of elements outside `G`. -/
theorem card_symmDiff_symmDiff_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) {F G : Finset ι}
    (h : Disjoint F G) :
    (((s ∆ F) ∆ G).card : ℤ) - (s ∆ F).card = ((s ∆ G).card : ℤ) - s.card := by
  have hmem : ∀ j ∈ G, (j ∈ s ∆ F ↔ j ∈ s) := fun j hj => by
    have hF : j ∉ F := fun hF => Finset.disjoint_left.1 h hF hj
    simp [Finset.mem_symmDiff, hF]
  have h1 : G \ (s ∆ F) = G \ s := by
    ext j
    simp only [Finset.mem_sdiff]
    exact and_congr_right fun hj => not_congr (hmem j hj)
  have h2 : G ∩ (s ∆ F) = G ∩ s := by
    ext j
    simp only [Finset.mem_inter]
    exact and_congr_right fun hj => hmem j hj
  rw [card_symmDiff_sub_card, card_symmDiff_sub_card, h1, h2]

/-! ## Sums of Kronecker products -/

/-- The partial trace of a sum of Kronecker products is the sum of the second factors, weighted with
the traces of the first factors. -/
theorem partialTraceLeft_sum_kronecker {a m ι : Type} [Fintype a] [Fintype ι]
    (A : ι → Matrix a a ℂ) (B : ι → Matrix m m ℂ) :
    partialTraceLeft (∑ i, A i ⊗ₖ B i) = ∑ i, (A i).trace • B i := by
  ext x y
  simp only [partialTraceLeft, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    Matrix.trace, Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_comm

/-- The map `A ↦ A ⊗ 1` is additive. -/
theorem sum_kronecker_one {a m ι : Type} [Fintype ι] [DecidableEq m] (A : ι → Matrix a a ℂ) :
    ∑ i, A i ⊗ₖ (1 : Matrix m m ℂ) = (∑ i, A i) ⊗ₖ (1 : Matrix m m ℂ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

/-! ## Sums over the syndromes -/

section SyndromeSum

variable {k : ℕ} {m : Type}

/-- The Pauli operator `g`, together with an operator `B s` on the bath that depends on the
syndrome `s`. -/
def syndromeSum (g : PauliChain k) (B : Finset (Check k) → Matrix m m ℂ) :
    Matrix (Spins k × m) (Spins k × m) ℂ :=
  ∑ s, (pauli g * Psyn k (boolSyndrome s)) ⊗ₖ B s

/-- Two Pauli operators commute up to their commutation sign. -/
theorem pauli_mul_pauli (g h : PauliChain k) :
    pauli g * pauli h = sign g h • (pauli h * pauli g) := by
  have h1 := U_mul_U (b := Unit) g h
  have hU : ∀ g : PauliChain k, U Unit g = pauli g ⊗ₖ (1 : Matrix Unit Unit ℂ) := ampl_pauliOp
  rw [hU, hU, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
    ← Matrix.smul_kronecker] at h1
  ext x y
  have h2 := congrFun (congrFun h1 (x, ())) (y, ())
  simpa [Matrix.kroneckerMap_apply] using h2

/-- The sum over all syndromes does not change if a set of checks is flipped in all of them. -/
theorem sum_symmDiff {M : Type*} [AddCommMonoid M] (F : Finset (Check k))
    (f : Finset (Check k) → M) : ∑ s, f (s ∆ F) = ∑ s, f s :=
  Equiv.sum_comp (Function.Involutive.toPerm (fun s : Finset (Check k) => s ∆ F)
    fun s => symmDiff_symmDiff_cancel_right F s) f

/-- A Pauli operator `h` moves the syndrome. If `B` does not change under this move, then `h`
commutes with the sum up to the commutation sign of `g` and `h`. -/
theorem pauli_mul_syndromeSum [Fintype m] [DecidableEq m] (g h : PauliChain k)
    {B : Finset (Check k) → Matrix m m ℂ} (hB : ∀ s, B (s ∆ flipSet k h) = B s) :
    (pauli h ⊗ₖ (1 : Matrix m m ℂ)) * syndromeSum g B =
      sign h g • (syndromeSum g B * (pauli h ⊗ₖ (1 : Matrix m m ℂ))) := by
  have hl : ∀ s, (pauli h ⊗ₖ (1 : Matrix m m ℂ)) *
      ((pauli g * Psyn k (boolSyndrome s)) ⊗ₖ B s) = sign h g •
        ((pauli g * Psyn k (boolSyndrome (s ∆ flipSet k h)) * pauli h) ⊗ₖ B (s ∆ flipSet k h)) := by
    intro s
    rw [← Matrix.mul_kronecker_mul, one_mul, ← mul_assoc, pauli_mul_pauli, smul_mul_assoc,
      mul_assoc (pauli g), pauli_mul_Psyn, ← mul_assoc, Matrix.smul_kronecker, hB]
  have hr : ∀ s, ((pauli g * Psyn k (boolSyndrome s)) ⊗ₖ B s) * (pauli h ⊗ₖ (1 : Matrix m m ℂ)) =
      (pauli g * Psyn k (boolSyndrome s) * pauli h) ⊗ₖ B s := by
    intro s
    rw [← Matrix.mul_kronecker_mul, mul_one]
  rw [syndromeSum, Finset.mul_sum, Finset.sum_mul]
  simp only [hl, hr]
  rw [← Finset.smul_sum, sum_symmDiff (flipSet k h) fun s =>
    (pauli g * Psyn k (boolSyndrome s) * pauli h) ⊗ₖ B s]

/-- If all operators on the bath are isometries, then so is the sum. -/
theorem syndromeSum_isometry [Fintype m] [DecidableEq m] (g : PauliChain k)
    {B : Finset (Check k) → Matrix m m ℂ} (hB : ∀ s, (B s)ᴴ * B s = 1) :
    (syndromeSum g B)ᴴ * syndromeSum g B = 1 := by
  have h1 : ∀ s t, ((pauli g * Psyn k (boolSyndrome s)) ⊗ₖ B s)ᴴ *
      ((pauli g * Psyn k (boolSyndrome t)) ⊗ₖ B t) =
        if s = t then Psyn k (boolSyndrome s) ⊗ₖ (1 : Matrix m m ℂ) else 0 := by
    intro s t
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul,
      (Psyn_isHermitian k _).eq, mul_assoc, ← mul_assoc (pauli g)ᴴ, pauli_conjTranspose_mul_self,
      one_mul, Psyn_mul_Psyn]
    split_ifs with h h' h'
    · rw [h', hB]
    · exact absurd (decide_mem_injective h) h'
    · exact absurd (congrArg boolSyndrome h') h
    · exact Matrix.zero_kronecker _
  have h2 : ∑ s : Finset (Check k), Psyn k (boolSyndrome s) = 1 :=
    (sum_finset_eq (Psyn k)).trans (sum_Psyn k)
  rw [syndromeSum, Matrix.conjTranspose_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_kronecker_one, h2, Matrix.one_kronecker_one]

/-! ## The partial trace over the spins -/

/-- The partial trace of the sum is a combination of the operators on the bath. -/
theorem partialTraceLeft_syndromeSum (g : PauliChain k) (B : Finset (Check k) → Matrix m m ℂ) :
    partialTraceLeft (syndromeSum g B) =
      ∑ s, (pauli g * Psyn k (boolSyndrome s)).trace • B s :=
  partialTraceLeft_sum_kronecker _ _

/-- A Pauli operator that flips a check maps every syndrome space to an orthogonal space. -/
theorem trace_pauli_mul_Psyn_of_flipSet {g : PauliChain k} (hg : flipSet k g ≠ ∅)
    (s : Finset (Check k)) : (pauli g * Psyn k (boolSyndrome s)).trace = 0 := by
  have h1 : pauli g * Psyn k (boolSyndrome s) =
      Psyn k (boolSyndrome (s ∆ flipSet k g)) * pauli g * Psyn k (boolSyndrome s) := by
    rw [← pauli_mul_Psyn, mul_assoc, Psyn_mul_Psyn, ite_eq_left rfl]
  have h2 : boolSyndrome s ≠ boolSyndrome (s ∆ flipSet k g) := fun h =>
    hg (symmDiff_eq_left.1 (decide_mem_injective h).symm)
  rw [h1, Matrix.trace_mul_comm, ← mul_assoc, Psyn_mul_Psyn, ite_eq_right h2, zero_mul,
    Matrix.trace_zero]

/-- If the conjugation with a Pauli operator maps `M` to `-N`, then `Tr M = -Tr N`. -/
theorem trace_eq_neg_trace {h : PauliChain k} {M N : Matrix (Spins k) (Spins k) ℂ}
    (hMN : pauli h * M = -(N * pauli h)) : M.trace = -N.trace := by
  calc M.trace = ((pauli h)ᴴ * (pauli h * M)).trace := by
        rw [← mul_assoc, pauli_conjTranspose_mul_self, one_mul]
    _ = -N.trace := by
        rw [hMN, mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm, mul_assoc,
          pauli_mul_conjTranspose_self, mul_one]

/-- If `h` anticommutes with `g`, then the traces of `g` on the syndrome spaces of `s` and of
`s ∆ flipSet k h` are opposite. -/
theorem trace_pauli_mul_Psyn_of_sign {g h : PauliChain k} (hgh : sign h g = -1)
    (s : Finset (Check k)) : (pauli g * Psyn k (boolSyndrome s)).trace =
      -(pauli g * Psyn k (boolSyndrome (s ∆ flipSet k h))).trace :=
  trace_eq_neg_trace (h := h) <| by
    rw [← mul_assoc, pauli_mul_pauli, hgh, neg_one_smul, neg_mul, mul_assoc, pauli_mul_Psyn,
      ← mul_assoc]

/-- The partial trace over the spins vanishes if `g` flips a check. -/
theorem partialTraceLeft_syndromeSum_of_flipSet {g : PauliChain k} (hg : flipSet k g ≠ ∅)
    (B : Finset (Check k) → Matrix m m ℂ) : partialTraceLeft (syndromeSum g B) = 0 := by
  rw [partialTraceLeft_syndromeSum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [trace_pauli_mul_Psyn_of_flipSet hg, zero_smul]

/-- The partial trace over the spins vanishes if a Pauli operator `h` anticommutes with `g` and does
not change the operators on the bath. -/
theorem partialTraceLeft_syndromeSum_of_sign {g h : PauliChain k} (hgh : sign h g = -1)
    {B : Finset (Check k) → Matrix m m ℂ} (hB : ∀ s, B (s ∆ flipSet k h) = B s) :
    partialTraceLeft (syndromeSum g B) = 0 := by
  have h1 : partialTraceLeft (syndromeSum g B) = -partialTraceLeft (syndromeSum g B) := by
    conv_lhs => rw [partialTraceLeft_syndromeSum]
    rw [partialTraceLeft_syndromeSum, ← Finset.sum_neg_distrib,
      ← sum_symmDiff (flipSet k h) fun s => -((pauli g * Psyn k (boolSyndrome s)).trace • B s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [trace_pauli_mul_Psyn_of_sign hgh s, hB, neg_smul]
  ext x y
  exact self_eq_neg.1 (congrFun (congrFun h1 x) y)

/-- Every Pauli operator other than the identity anticommutes with a Pauli operator. -/
theorem exists_sign_eq_neg_one {g : PauliChain k} (hg : g ≠ 0) :
    ∃ h : PauliChain k, sign h g = -1 := by
  by_cases h1 : g.1 = 0
  · have h2 : g.2 ≠ 0 := fun h2 => hg (Prod.ext h1 h2)
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h2
    refine ⟨(singleSlotChain p.1 p.2, 0), ?_⟩
    rw [sign_comm, sign_right_zero, pauliPhase_eq_neg_one_iff,
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, sum_mul_singleSlotChain]
    exact hp
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 h1
    refine ⟨(0, singleSlotChain p.1 p.2), ?_⟩
    rw [sign_comm, sign_left_zero, pauliPhase_eq_neg_one_iff, sum_mul_singleSlotChain]
    exact hp

/-- The trace of a Pauli operator other than the identity vanishes. -/
theorem trace_pauli {g : PauliChain k} (hg : g ≠ 0) : (pauli g).trace = 0 := by
  obtain ⟨h, hh⟩ := exists_sign_eq_neg_one hg
  exact self_eq_neg.1 (trace_eq_neg_trace (h := h) (by rw [pauli_mul_pauli, hh, neg_one_smul]))

end SyndromeSum

end ClockCouplingSupport

end SharedBath
