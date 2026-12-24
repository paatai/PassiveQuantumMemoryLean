import SharedBath.CouplingPauli

/-!
# Syndrome projections and operators with Pauli commutation relations

Every check projection of a CSS code is zero or has the form `(1 - S)/2` with a Pauli operator `S`.
Let `W` be a matrix on the spins and the bath which commutes with all Pauli operators up to the
commutation signs of a fixed Pauli operator `g`. Then `W` maps the space with syndrome `σ` to the
space whose syndrome is `σ` with the checks that anticommute with `g` flipped (`mul_proj`). This
applies to the Pauli operator `g` itself and to the Pauli components of an arbitrary operator.

The second part collects the resolution of the identity by syndrome projections, indexed by the
finite sets of violated checks.
-/

noncomputable section

namespace SharedBath.CouplingChecks

open scoped symmDiff
open CouplingPauli

variable {L q : ℕ} {b : Type} [Fintype b] [DecidableEq b]

/-! ## Commutation with the checks -/

/-- The chains of the Pauli operator that belongs to a check. -/
def checkChain {r₀ m : ℕ} (ω : Box3D L → LocalCSSDescriptor q r₀ m) :
    StaticCSSCheckIdx L q m → Chains L q
  | Sum.inl (v, s) => (singleSlotChain v s, 0)
  | Sum.inr (Sum.inl (v, i)) => (0, descriptorCheckXChain ω v i)
  | Sum.inr (Sum.inr (v, i)) => (descriptorCheckZChain ω v i, 0)

theorem pauliPhase_eq_neg_one_iff {Q : Type*} [Fintype Q] (a c : Q → ZMod 2) :
    pauliPhase a c = -1 ↔ ∑ p, a p * c p ≠ 0 := by
  unfold pauliPhase
  split_ifs with h
  · simp only [h, ne_eq, not_true_eq_false, iff_false]
    norm_num
  · simp only [ne_eq, h, not_false_eq_true]

theorem sign_left_zero (g : Chains L q) (c : BoxSlot3D L q → ZMod 2) :
    sign g (0, c) = pauliPhase g.1 c := by
  simp [sign, pauliPhase]

theorem sign_right_zero (g : Chains L q) (c : BoxSlot3D L q → ZMod 2) :
    sign g (c, 0) = pauliPhase c g.2 := by
  simp [sign, pauliPhase]

theorem pauliOp_left_zero (c : BoxSlot3D L q → ZMod 2) :
    pauliOp ((0, c) : Chains L q) = weylPauliX c := by
  change weylPauliX c * weylPauliZ 0 = weylPauliX c
  rw [weylPauliZ_zero, mul_one]

theorem pauliOp_right_zero (c : BoxSlot3D L q → ZMod 2) :
    pauliOp ((c, 0) : Chains L q) = weylPauliZ c := by
  change weylPauliX 0 * weylPauliZ c = weylPauliZ c
  rw [weylPauliX_zero, one_mul]

/-- A check projection is zero and is never flipped, or it has the form `(1 - S)/2` with a Pauli
operator `S` and is flipped by the Pauli operators that anticommute with `S`. -/
theorem staticCSSCheckProj_cases {r₀ m : ℕ} (ω : Box3D L → LocalCSSDescriptor q r₀ m)
    (j : StaticCSSCheckIdx L q m) :
    (staticCSSCheckProj ω j = 0 ∧ ∀ g : Chains L q, staticCSSPauliFlip ω g.1 g.2 j = false) ∨
      (staticCSSCheckProj ω j = (2 : ℂ)⁻¹ • (1 - pauliOp (checkChain ω j)) ∧
        ∀ g : Chains L q,
          staticCSSPauliFlip ω g.1 g.2 j = true ↔ sign g (checkChain ω j) = -1) := by
  rcases j with ⟨v, s⟩ | ⟨v, i⟩ | ⟨v, i⟩
  · by_cases h : (ω v).activeSlot s = false
    · refine Or.inr ⟨?_, fun g => ?_⟩
      · simp only [staticCSSCheckProj, h, checkChain, pauliOp_right_zero, weylCheckProjZ, ite_true]
      · simp only [staticCSSPauliFlip, checkChain, sign_right_zero, pauliPhase_eq_neg_one_iff, h,
          beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    · refine Or.inl ⟨ite_eq_right h, fun g => ?_⟩
      simp [staticCSSPauliFlip, h]
  · by_cases h : i.val < (ω v).numXChecks.val
    · refine Or.inr ⟨?_, fun g => ?_⟩
      · simp only [staticCSSCheckProj, h, checkChain, pauliOp_left_zero, weylCheckProjX, ite_true]
      · simp only [staticCSSPauliFlip, checkChain, sign_left_zero, pauliPhase_eq_neg_one_iff, h,
          decide_true, Bool.true_and, decide_eq_true_eq]
    · refine Or.inl ⟨ite_eq_right h, fun g => ?_⟩
      simp [staticCSSPauliFlip, h]
  · by_cases h : i.val < (ω v).numZChecks.val
    · refine Or.inr ⟨?_, fun g => ?_⟩
      · simp only [staticCSSCheckProj, h, checkChain, pauliOp_right_zero, weylCheckProjZ, ite_true]
      · simp only [staticCSSPauliFlip, checkChain, sign_right_zero, pauliPhase_eq_neg_one_iff, h,
          decide_true, Bool.true_and, decide_eq_true_eq]
    · refine Or.inl ⟨ite_eq_right h, fun g => ?_⟩
      simp [staticCSSPauliFlip, h]

/-- If `W S = S W`, then `W` commutes with `(1 - S)/2`. -/
theorem mul_half_one_sub_of_comm {A : Type*} [Ring A] [Algebra ℂ A] {W S : A}
    (h : W * S = S * W) : W * ((2 : ℂ)⁻¹ • (1 - S)) = (2 : ℂ)⁻¹ • (1 - S) * W := by
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h, mul_one, one_mul]

/-- If `W S = - S W`, then `W` exchanges `(1 - S)/2` with its complement. -/
theorem mul_half_one_sub_of_anticomm {A : Type*} [Ring A] [Algebra ℂ A] {W S : A}
    (h : W * S = -(S * W)) :
    W * ((2 : ℂ)⁻¹ • (1 - S)) = (1 - (2 : ℂ)⁻¹ • (1 - S)) * W := by
  have h2 : (1 : A) = (2 : ℂ)⁻¹ • (1 + 1) := by
    rw [← two_smul ℂ (1 : A), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have h3 : (1 : A) - (2 : ℂ)⁻¹ • (1 - S) = (2 : ℂ)⁻¹ • (1 + S) := by
    nth_rewrite 1 [h2]
    rw [← smul_sub]
    congr 1
    abel
  rw [h3, mul_smul_comm, smul_mul_assoc, mul_sub, add_mul, h, mul_one, one_mul, sub_neg_eq_add]

/-- Exchange of an operator `W` with a product of projections and complementary projections. -/
theorem mul_list_prod {A ι : Type*} [Ring A] {W : A} {Q : ι → A} {f : ι → Bool}
    (h : ∀ i, W * Q i = (if f i then 1 - Q i else Q i) * W) (σ : ι → Bool) (l : List ι) :
    W * (l.map fun i => if σ i then Q i else 1 - Q i).prod =
      (l.map fun i => if xor (σ i) (f i) then Q i else 1 - Q i).prod * W := by
  have h' : ∀ i, W * (if σ i then Q i else 1 - Q i) =
      (if xor (σ i) (f i) then Q i else 1 - Q i) * W := by
    intro i
    have hi := h i
    cases hσ : σ i <;> cases hf : f i <;>
      simp only [hf, Bool.false_eq_true, Bool.xor_false, Bool.false_xor, Bool.true_xor,
        Bool.not_true, ite_true, ite_false] at hi ⊢
    · rw [mul_sub, hi, sub_mul, mul_one, one_mul]
    · rw [mul_sub, hi, sub_mul, mul_one, one_mul, sub_sub_cancel]
    · exact hi
    · exact hi
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, h', mul_assoc,
      ih, mul_assoc]

/-- A matrix with the commutation signs of `g` exchanges a check projection with itself, or with its
complement if the check anticommutes with `g`. -/
theorem mul_ampl_staticCSSCheckProj {r₀ m : ℕ} (ω : Box3D L → LocalCSSDescriptor q r₀ m)
    {W : Matrix (Conf L q × b) (Conf L q × b) ℂ} {g : Chains L q}
    (hW : ∀ h : Chains L q, W * U b h = sign g h • (U b h * W)) (j : StaticCSSCheckIdx L q m) :
    W * ampl L q b (staticCSSCheckProj ω j) =
      (if staticCSSPauliFlip ω g.1 g.2 j then 1 - ampl L q b (staticCSSCheckProj ω j)
        else ampl L q b (staticCSSCheckProj ω j)) * W := by
  rcases staticCSSCheckProj_cases ω j with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁ g, map_zero, mul_zero, ite_eq_right Bool.false_ne_true, zero_mul]
  · have hU : ampl L q b (staticCSSCheckProj ω j) =
        (2 : ℂ)⁻¹ • (1 - U b (checkChain ω j)) := by
      rw [h₀, map_smul, map_sub, map_one]
      rfl
    have hW' := hW (checkChain ω j)
    rw [hU]
    rcases sign_eq_one_or g (checkChain ω j) with h | h
    · have hf : staticCSSPauliFlip ω g.1 g.2 j = false := by
        rw [← Bool.not_eq_true, h₁ g, h]
        norm_num
      rw [h, one_smul] at hW'
      rw [hf, ite_eq_right Bool.false_ne_true]
      exact mul_half_one_sub_of_comm hW'
    · rw [h, neg_one_smul] at hW'
      rw [(h₁ g).2 h, ite_eq_left rfl]
      exact mul_half_one_sub_of_anticomm hW'

/-! ## Commutation with the syndrome projections -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (sys : IndexedCommutingProjectorHamiltonian 3 L (UniformSite3D L (CodeSlotConfig q)) ι)

/-- The matrix of a syndrome projection as a product over all checks. -/
theorem ampl_syndromeProjector (σ : ι → Bool) :
    ampl L q b (sys.syndromeProjector σ) =
      ((Finset.univ : Finset ι).toList.map fun i =>
        if σ i then ampl L q b (sys.checkProj i) else 1 - ampl L q b (sys.checkProj i)).prod := by
  unfold IndexedCommutingProjectorHamiltonian.syndromeProjector
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply]
  split_ifs
  · rfl
  · rw [map_sub, map_one]

/-- An operator that exchanges every check projection with itself or with its complement flips the
corresponding checks of the syndrome. -/
theorem mul_ampl_syndromeProjector {W : Matrix (Conf L q × b) (Conf L q × b) ℂ} {f : ι → Bool}
    (h : ∀ i, W * ampl L q b (sys.checkProj i) =
      (if f i then 1 - ampl L q b (sys.checkProj i) else ampl L q b (sys.checkProj i)) * W)
    (σ : ι → Bool) :
    W * ampl L q b (sys.syndromeProjector σ) =
      ampl L q b (sys.syndromeProjector fun i => xor (σ i) (f i)) * W := by
  rw [ampl_syndromeProjector, ampl_syndromeProjector]
  exact mul_list_prod h σ _

/-! ## The resolution of the identity -/

/-- The matrix of the projection onto the space where exactly the checks in `s` are violated. -/
def proj (b : Type) [Fintype b] [DecidableEq b] (s : Finset ι) :
    Matrix (Conf L q × b) (Conf L q × b) ℂ :=
  ampl L q b (sys.syndromeProjector fun i => decide (i ∈ s))

/-- The syndrome projections are self-adjoint. -/
theorem proj_isHermitian (s : Finset ι) : (proj sys b s).IsHermitian := by
  have h := ((_root_.syndrome_resolution_indexed sys).2.1 fun i => decide (i ∈ s)).isSelfAdjoint
  change star (proj sys b s) = proj sys b s
  rw [proj, ← map_star, h.star_eq]

omit [Fintype ι] in
theorem decide_mem_injective :
    Function.Injective fun (s : Finset ι) (i : ι) => decide (i ∈ s) := by
  intro s t h
  ext i
  exact decide_eq_decide.1 (congrFun h i)

/-- The syndrome projections are idempotent and mutually orthogonal. -/
theorem proj_mul_proj (s t : Finset ι) :
    proj sys b s * proj sys b t = if s = t then proj sys b s else 0 := by
  unfold proj
  rw [← map_mul]
  split_ifs with h
  · subst h
    exact congrArg _ ((_root_.syndrome_resolution_indexed sys).2.1 _).isIdempotentElem
  · rw [(_root_.syndrome_resolution_indexed sys).2.2.1 _ _ fun h' => h (decide_mem_injective h'),
      map_zero]

/-- A sum over all syndromes, as a sum over the finite sets of violated checks. -/
theorem sum_finset_eq {M : Type*} [AddCommMonoid M] (F : (ι → Bool) → M) :
    ∑ s : Finset ι, F (fun i => decide (i ∈ s)) = ∑ σ : ι → Bool, F σ := by
  refine Finset.sum_bijective (fun (s : Finset ι) (i : ι) => decide (i ∈ s))
    ⟨decide_mem_injective, fun σ => ⟨Finset.univ.filter fun i => σ i = true, ?_⟩⟩
    (fun _ => by simp) fun _ _ => rfl
  funext i
  simp

/-- The syndrome projections add up to the identity. -/
theorem sum_proj : ∑ s, proj sys b s = 1 := by
  unfold proj
  rw [sum_finset_eq fun σ => ampl L q b (sys.syndromeProjector σ), ← map_sum,
    (_root_.syndrome_resolution_indexed sys).2.2.2.1, map_one]

/-- If all checks have weight one, then `∑ s, |s| P s` is the sum of all check projections. -/
theorem sum_card_smul_proj (hw : ∀ i, sys.weight i = 1) :
    ∑ s : Finset ι, (s.card : ℂ) • proj sys b s = ampl L q b (∑ i, sys.checkProj i) := by
  have hE : ∀ s : Finset ι,
      (sys.syndromeEnergy fun i => decide (i ∈ s)) = s.card := by
    intro s
    unfold IndexedCommutingProjectorHamiltonian.syndromeEnergy
    simp [hw]
  have hH : sys.H0 = ∑ i, sys.checkProj i := by
    unfold IndexedCommutingProjectorHamiltonian.H0
    simp [hw]
  have hs : ∀ s : Finset ι, (s.card : ℂ) • proj sys b s =
      ampl L q b (sys.H0 * sys.syndromeProjector fun i => decide (i ∈ s)) := by
    intro s
    rw [(_root_.syndrome_resolution_indexed sys).2.2.2.2.1, hE, map_smul]
    rfl
  rw [Finset.sum_congr rfl fun s _ => hs s,
    sum_finset_eq fun σ => ampl L q b (sys.H0 * sys.syndromeProjector σ), ← map_sum,
    ← Finset.mul_sum, (_root_.syndrome_resolution_indexed sys).2.2.2.1, mul_one, hH]

/-! ## Flip sets -/

/-- The checks that anticommute with the Pauli operator `g`. -/
def flips {r₀ m : ℕ} (ω : Box3D L → LocalCSSDescriptor q r₀ m) (g : Chains L q) :
    Finset (StaticCSSCheckIdx L q m) :=
  Finset.univ.filter fun j => staticCSSPauliFlip ω g.1 g.2 j = true

/-- A matrix with the commutation signs of `g` flips the checks that anticommute with `g`. -/
theorem mul_proj {r₀ m : ℕ} {ω : Box3D L → LocalCSSDescriptor q r₀ m}
    (hω : ValidDescriptorField ω) {W : Matrix (Conf L q × b) (Conf L q × b) ℂ} {g : Chains L q}
    (hW : ∀ h : Chains L q, W * U b h = sign g h • (U b h * W))
    (s : Finset (StaticCSSCheckIdx L q m)) :
    W * proj (staticCSSSystem ω hω) b s = proj (staticCSSSystem ω hω) b (s ∆ flips ω g) * W := by
  have h := mul_ampl_syndromeProjector (staticCSSSystem ω hω)
    (mul_ampl_staticCSSCheckProj ω hW) fun j => decide (j ∈ s)
  have hs : (fun j => xor (decide (j ∈ s)) (staticCSSPauliFlip ω g.1 g.2 j)) =
      fun j => decide (j ∈ s ∆ flips ω g) := by
    funext j
    have hj : staticCSSPauliFlip ω g.1 g.2 j = decide (j ∈ flips ω g) := by
      simp [flips]
    rw [hj, Bool.eq_iff_iff]
    simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Finset.mem_symmDiff]
    tauto
  rw [hs] at h
  exact h

/-- The projection onto the space with violated checks `s` vanishes, or `s` is the flip set of a
Pauli operator. -/
theorem exists_flips_eq {r₀ m : ℕ} {ω : Box3D L → LocalCSSDescriptor q r₀ m}
    (hω : ValidDescriptorField ω) {s : Finset (StaticCSSCheckIdx L q m)}
    (hs : proj (staticCSSSystem ω hω) b s ≠ 0) : ∃ g : Chains L q, flips ω g = s := by
  have h : (staticCSSSystem ω hω).syndromeProjector (fun j => decide (j ∈ s)) ≠ 0 := by
    intro h
    exact hs (by rw [proj, h, map_zero])
  obtain ⟨a, c, hac, -⟩ := exists_chains_of_syndromeProjector_ne_zero ω hω _ h
  refine ⟨(a, c), ?_⟩
  ext j
  have hj := congrFun hac j
  simp only [flips, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hj, decide_eq_true_eq]

end SharedBath.CouplingChecks
