import SharedBath.FieldWord

/-!
# Admissible weights from words of contractions

Let `E` be a heat kernel and let `w` be a word of `N = 2 ^ (p + 1)` slots in which all inserted
operators are contractions that flip few checks (`Contraction`). For a contraction `X` on `ℂ^n`
that flips the checks of a fixed set, the numbers `|Tr (word E w * (X * P s ⊗ 1))|` define a weight
on the syndromes `s`.

* `norm_trace_word_mul_le`: the trace of such a word is at most the partition function.
* `WindowAt`: the window bound for all words of contractions of a given length.
* `admissible_word`: if the window bound holds, then the weight above is admissible, up to a
  normalization. The phases of the traces are absorbed into the last slot of the word.
* `exists_contraction_of_inserted`: a word that arises by one insertion from the word without
  insertions is a word of contractions.
-/

noncomputable section

namespace SharedBath.FieldWeight

open scoped Matrix Kronecker symmDiff Matrix.Norms.L2Operator
open Window

variable {n I Λ Γ O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

theorem mul_le_one_of_le {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy0 hx).trans hy

/-- The block diagonal matrices form a representation of the algebra of families of matrices. -/
def blockHom : (O → Matrix n n ℂ) →⋆ₙₐ[ℂ] Matrix (n × O) (n × O) ℂ where
  toFun L := Matrix.blockDiagonal L
  map_smul' z L := Matrix.blockDiagonal_smul z L
  map_zero' := Matrix.blockDiagonal_zero
  map_add' := Matrix.blockDiagonal_add
  map_mul' := Matrix.blockDiagonal_mul
  map_star' L := (Matrix.blockDiagonal_conjTranspose L).symm

/-- The norm of a block diagonal matrix is at most the largest norm of a block. -/
theorem norm_blockDiagonal_le {L : O → Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C) (hL : ∀ ν, ‖L ν‖ ≤ C) :
    ‖Matrix.blockDiagonal L‖ ≤ C :=
  (NonUnitalStarAlgHom.norm_apply_le (blockHom (n := n) (O := O)) L).trans
    ((pi_norm_le_iff_of_nonneg hC).2 hL)

theorem norm_kronecker_one_le {X : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C) (hX : ‖X‖ ≤ C) :
    ‖X ⊗ₖ (1 : Matrix O O ℂ)‖ ≤ C := by
  rw [Matrix.kronecker_one]
  exact norm_blockDiagonal_le hC fun _ => hX

omit [Fintype n] [DecidableEq n] [Fintype O] in
theorem sum_mem_kronecker_one {α : Type} (A : Finset α) (f : α → Matrix n n ℂ) :
    (∑ s ∈ A, f s) ⊗ₖ (1 : Matrix O O ℂ) = ∑ s ∈ A, f s ⊗ₖ (1 : Matrix O O ℂ) := by
  ext ⟨x, ν⟩ ⟨y, ν'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-! ## Slots with contractions -/

/-- The operators of the slot `S` are contractions, and they flip at most `t` checks altogether. -/
structure Contraction (M : SyndromeModel n I Λ Γ) (S : Slot n O) (t : ℕ) : Prop where
  norm_L_le : ∀ ν, ‖S.L ν‖ ≤ 1
  norm_R_le : ∀ ν, ‖S.R ν‖ ≤ 1
  flip : ∃ tL tR : Finset I, tL.card + tR.card ≤ t ∧
    (∀ ν s, S.L ν * M.P s = M.P (s ∆ tL) * S.L ν) ∧
    ∀ ν s, S.R ν * M.P s = M.P (s ∆ tR) * S.R ν

variable {M : SyndromeModel n I Λ Γ}

omit [Fintype O] [DecidableEq O] in
theorem Contraction.plain {S : Slot n O} {t : ℕ} (h : Contraction M S t) : S.Plain M 1 t where
  norm_le ν ν' := mul_le_one_of_le (h.norm_L_le ν) (norm_nonneg _) (h.norm_R_le ν')
  flip := h.flip

theorem Contraction.schatten_op_le {S : Slot n O} {t : ℕ} (h : Contraction M S t) (p : ℕ)
    (E : Matrix (n × O) (n × O) ℂ) : schatten p (S.op E) ≤ schatten p E := by
  have hL := norm_blockDiagonal_le zero_le_one h.norm_L_le
  have hR := norm_blockDiagonal_le zero_le_one h.norm_R_le
  refine (schatten_mul_le_right p _ _).trans ?_
  refine (mul_le_of_le_one_right (schatten_nonneg _ _) hR).trans ?_
  exact (schatten_mul_le_left p _ _).trans (mul_le_of_le_one_left (schatten_nonneg _ _) hL)

/-- The trace of a word of contractions is at most the trace without the contractions. -/
theorem norm_trace_word_mul_le {p : ℕ} (E : Matrix (n × O) (n × O) ℂ) {w : List (Slot n O)}
    {ts : List ℕ} (hw : w.length = 2 ^ (p + 1)) (h : List.Forall₂ (Contraction M) w ts)
    {C : Matrix (n × O) (n × O) ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(word E w * C).trace‖ ≤ schatten p E ^ 2 ^ (p + 1) := by
  refine (norm_trace_prod_mul_le p hC (w.map (Slot.op E)) (by rw [List.length_map, hw])).trans ?_
  rw [← hw, List.map_map]
  clear hw
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine mul_le_mul (h₁.schatten_op_le p E) ih ?_ (schatten_nonneg _ _)
    rw [← List.map_map]
    exact prod_schatten_nonneg p _

/-- A contraction on the right of a word of contractions is absorbed into the last slot. -/
theorem exists_absorb {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) {t : Finset I}
    (hXP : ∀ s, X * M.P s = M.P (s ∆ t) * X) (E : Matrix (n × O) (n × O) ℂ)
    {w : List (Slot n O)} {ts : List ℕ} (h : List.Forall₂ (Contraction M) w ts) (hw : w ≠ []) :
    ∃ (w' : List (Slot n O)) (ts' : List ℕ), w'.length = w.length ∧
      List.Forall₂ (Contraction M) w' ts' ∧ ts'.sum = ts.sum + t.card ∧
      word E w' = word E w * (X ⊗ₖ (1 : Matrix O O ℂ)) := by
  induction h with
  | nil => exact absurd rfl hw
  | @cons S t₀ w ts h₁ h₂ ih =>
    rcases eq_or_ne w [] with rfl | hne
    · obtain rfl := List.forall₂_nil_left_iff.1 h₂
      obtain ⟨tL, tR, h3, h4, h5⟩ := h₁.flip
      refine ⟨[⟨S.L, fun ν => S.R ν * X⟩], [t₀ + t.card], rfl, ?_, by simp, ?_⟩
      · refine List.Forall₂.cons ⟨h₁.norm_L_le, fun ν => ?_, tL, t ∆ tR, ?_, h4, fun ν s => ?_⟩
          List.Forall₂.nil
        · exact (norm_mul_le _ _).trans (mul_le_one_of_le (h₁.norm_R_le ν) (norm_nonneg _) hX)
        · have h6 : (t ∆ tR).card ≤ t.card + tR.card :=
            (Finset.card_le_card symmDiff_le_sup).trans (Finset.card_union_le _ _)
          omega
        · change S.R ν * X * M.P s = M.P (s ∆ (t ∆ tR)) * (S.R ν * X)
          rw [mul_assoc, hXP, ← mul_assoc, h5, mul_assoc, symmDiff_assoc]
      · simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Slot.op, Matrix.kronecker_one, Matrix.blockDiagonal_mul, mul_assoc]
    · obtain ⟨w', ts', h3, h4, h5, h6⟩ := ih hne
      refine ⟨S :: w', t₀ :: ts', by simp [h3], List.Forall₂.cons h₁ h4, ?_, ?_⟩
      · rw [List.sum_cons, List.sum_cons, h5, add_assoc]
      · simp only [word, List.map_cons, List.prod_cons] at h6 ⊢
        rw [h6, mul_assoc]

/-! ## The weight defined by a word -/

/-- The window bound for all words of `2 ^ (p + 1)` slots with contractions, with the constant `Z`
in place of the partition function. -/
def WindowAt (M : SyndromeModel n I Λ Γ) (E : Matrix (n × O) (n × O) ℂ) (T θ Z : ℝ) (p : ℕ) :
    Prop :=
  ∀ (g : Γ) (w : List (Slot n O)) (ts : List ℕ), w.length = 2 ^ (p + 1) →
    List.Forall₂ (Contraction M) w ts → ∀ q, q ⊆ M.syn g →
      ‖(word E w * (M.D (M.syn g \ q) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ ≤
        Z * Real.exp (-T * (θ * (M.syn g).card - 2 * q.card) + 2 * T * ts.sum)

/-- A sum of absolute values of traces is one trace, with phases in front of the projections. -/
theorem exists_phase (W : Matrix (n × O) (n × O) ℂ) (X : Matrix n n ℂ) :
    ∃ φ : Finset I → ℂ, (∀ s, ‖φ s‖ = 1) ∧ ∀ A : Finset (Finset I),
      ((∑ s ∈ A, ‖(W * ((X * M.P s) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ : ℝ) : ℂ) =
        (W * ((X * ∑ s ∈ A, φ s • M.P s) ⊗ₖ (1 : Matrix O O ℂ))).trace := by
  choose φ hφ1 hφ2 using fun s : Finset I =>
    Complex.exists_norm_eq_mul_self (W * ((X * M.P s) ⊗ₖ (1 : Matrix O O ℂ))).trace
  refine ⟨φ, hφ1, fun A => ?_⟩
  rw [Finset.mul_sum, sum_mem_kronecker_one, Finset.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hφ2 s, mul_smul_comm, Matrix.smul_kronecker, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

/-- If the window bound holds for words of contractions, then the traces with the projections `P s`
define an admissible weight. -/
theorem admissible_word {E : Matrix (n × O) (n × O) ℂ} {T θ Z : ℝ} {p m : ℕ} (hT : 0 ≤ T)
    (hZ : 0 < Z) (hE : schatten p E ^ 2 ^ (p + 1) ≤ Z) (hwin : WindowAt M E T θ Z p)
    {w : List (Slot n O)} {ts : List ℕ} (hw : w.length = 2 ^ (p + 1))
    (h : List.Forall₂ (Contraction M) w ts) {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) {t : Finset I}
    (hXP : ∀ s, X * M.P s = M.P (s ∆ t) * X) (hm : ts.sum + t.card ≤ m) :
    Admissible M.syn T θ fun s =>
      ‖(word E w * ((X * M.P s) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ / (Z * Real.exp (2 * T * m)) := by
  have hden : 0 < Z * Real.exp (2 * T * m) := mul_pos hZ (Real.exp_pos _)
  obtain ⟨φ, hφ, hsum⟩ := exists_phase (M := M) (word E w) X
  have hfn : ‖fn M φ‖ ≤ 1 := norm_fn_le M zero_le_one fun s => (hφ s).le
  have hXφ : ‖X * fn M φ‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one_of_le hX (norm_nonneg _) hfn)
  have hreal : ∀ A : Finset (Finset I),
      ∑ s ∈ A, ‖(word E w * ((X * M.P s) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ =
        ‖(word E w * ((X * ∑ s ∈ A, φ s • M.P s) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ := fun A => by
    rw [← hsum, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun s _ => norm_nonneg _
  refine ⟨fun s => div_nonneg (norm_nonneg _) hden.le, fun s hs => ?_, ?_, fun g q hq => ?_⟩
  · refine M.P_realizable s fun h0 => hs ?_
    rw [h0, mul_zero, Matrix.zero_kronecker, mul_zero, Matrix.trace_zero, norm_zero, zero_div]
  · rw [← Finset.sum_div, div_le_one hden, hreal]
    refine ((norm_trace_word_mul_le E hw h (norm_kronecker_one_le zero_le_one hXφ)).trans
      hE).trans ?_
    exact le_mul_of_one_le_right hZ.le (Real.one_le_exp (by positivity))
  · rw [← Finset.sum_div, div_le_iff₀ hden, hreal]
    have hne : w ≠ [] := fun h0 => by
      rw [h0, List.length_nil] at hw
      exact pow_ne_zero _ two_ne_zero hw.symm
    have hflip : ∀ s, X * fn M φ * M.P s = M.P (s ∆ t) * (X * fn M φ) := fun s => by
      have h1 : fn M φ * M.P s = M.P s * fn M φ := by
        simp only [fn, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, M.P_mul,
          smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_assoc, h1, ← mul_assoc, hXP, mul_assoc]
    obtain ⟨w', ts', h1, h2, h3, h4⟩ := exists_absorb hXφ hflip E h hne
    have h5 : ∑ s with M.syn g \ q ⊆ s, φ s • M.P s = fn M φ * M.D (M.syn g \ q) := by
      rw [D_eq, fn_mul]
      simp only [fn, Finset.sum_filter, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    have h6 : word E w * ((X * ∑ s with M.syn g \ q ⊆ s, φ s • M.P s) ⊗ₖ (1 : Matrix O O ℂ)) =
        word E w' * (M.D (M.syn g \ q) ⊗ₖ (1 : Matrix O O ℂ)) := by
      rw [h5, h4, mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, mul_assoc]
    rw [h6]
    refine (hwin g w' ts' (h1.trans hw) h2 q hq).trans ?_
    rw [Real.exp_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hZ.le)
      (Real.exp_pos _).le
    have h7 : (ts'.sum : ℝ) ≤ m := by exact_mod_cast h3.trans_le hm
    exact mul_le_mul_of_nonneg_left h7 (by positivity)

/-! ## The word without insertions -/

/-- The slot without inserted operators. -/
def emptySlot : Slot n O := ⟨fun _ => 1, fun _ => 1⟩

theorem emptySlot_op (E : Matrix (n × O) (n × O) ℂ) : (emptySlot : Slot n O).op E = E := by
  have h : (Matrix.blockDiagonal fun _ : O => (1 : Matrix n n ℂ)) = 1 := Matrix.blockDiagonal_one
  rw [Slot.op, emptySlot, h, one_mul, mul_one]

theorem word_replicate_emptySlot (E : Matrix (n × O) (n × O) ℂ) (N : ℕ) :
    word E (List.replicate N (emptySlot : Slot n O)) = E ^ N := by
  rw [word, List.map_replicate, List.prod_replicate, emptySlot_op]

/-- The identity flips no check. -/
theorem one_mul_P (s : Finset I) : (1 : Matrix n n ℂ) * M.P s = M.P (s ∆ ∅) * 1 := by
  rw [one_mul, mul_one, ← Finset.bot_eq_empty, symmDiff_bot]

omit [Fintype O] [DecidableEq O] in
theorem contraction_emptySlot : Contraction M (emptySlot : Slot n O) 0 where
  norm_L_le _ := norm_one_le
  norm_R_le _ := norm_one_le
  flip := ⟨∅, ∅, le_rfl, fun _ => one_mul_P, fun _ => one_mul_P⟩

theorem weight_emptySlot (p : ℕ) (E : Matrix (n × O) (n × O) ℂ) :
    Slot.Weight p E (emptySlot : Slot n O) 1 where
  nonneg := zero_le_one
  norm_le _ _ := (mul_le_one_of_le norm_one_le (norm_nonneg _) norm_one_le).trans (by norm_num)
  schatten_le φ ψ := by
    change schatten p ((emptySlot : Slot n O).op E) ≤ _
    rw [emptySlot_op, one_mul]

theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) (N : ℕ) :
    List.Forall₂ R (List.replicate N a) (List.replicate N b) := by
  induction N with
  | zero => exact List.Forall₂.nil
  | succ N ih => exact List.Forall₂.cons h ih

omit [Fintype n] [Fintype O] [DecidableEq O] in
/-- Relabelings do not change a word without insertions. -/
theorem eq_replicate_of_relabel {N : ℕ} {w : List (Slot n O)}
    (h : List.Forall₂ (fun S S' => ∃ φ ψ : O → O, S' = S.relabel φ ψ)
      (List.replicate N emptySlot) w) : w = List.replicate N emptySlot := by
  induction N generalizing w with
  | zero => exact List.forall₂_nil_left_iff.1 h
  | succ N ih =>
    obtain ⟨S', w', ⟨φ, ψ, rfl⟩, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h
    rw [ih h2]
    rfl

omit [Fintype O] [DecidableEq O] in
/-- One insertion in the word without insertions gives a word of contractions. -/
theorem exists_contraction_of_inserted {W : Matrix n n ℂ} (hW : ‖W‖ ≤ 1) {t : Finset I}
    (hWP : ∀ s, W * M.P s = M.P (s ∆ t) * W) {N : ℕ} {w : List (Slot n O)}
    (h : Inserted W (List.replicate N emptySlot) w) :
    ∃ ts : List ℕ, w.length = N ∧ List.Forall₂ (Contraction M) w ts ∧ ts.sum = t.card := by
  obtain ⟨w₁, S, w₂, w₁', w₂', φ, ψ, g, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h6, h7, h8⟩ := List.replicate_eq_append_iff.1 h1
  rw [List.length_cons, List.replicate_succ, List.cons.injEq] at h8
  obtain ⟨rfl, h8⟩ := h8
  rw [h7] at h2
  rw [h8] at h3
  have hgW : ∀ ν, ‖g ν • W‖ ≤ 1 := fun ν => by
    rw [norm_smul]
    exact mul_le_one_of_le (h4 ν) (norm_nonneg _) hW
  have hgP : ∀ ν s, g ν • W * M.P s = M.P (s ∆ t) * g ν • W := fun ν s => by
    rw [smul_mul_assoc, hWP, mul_smul_comm]
  have key : ∀ S' : Slot n O, Contraction M S' t.card → w = w₁' ++ S' :: w₂' →
      ∃ ts : List ℕ, w.length = N ∧ List.Forall₂ (Contraction M) w ts ∧ ts.sum = t.card := by
    intro S' hS' hw
    refine ⟨List.replicate w₁.length 0 ++ t.card :: List.replicate w₂.length 0, ?_, ?_, ?_⟩
    · rw [hw, eq_replicate_of_relabel h2, eq_replicate_of_relabel h3, ← h6]
      simp
    · rw [hw, eq_replicate_of_relabel h2, eq_replicate_of_relabel h3]
      have h9 := forall₂_replicate (contraction_emptySlot (O := O) (M := M))
      exact List.rel_append (h9 _) (List.Forall₂.cons hS' (h9 _))
    · simp
  rcases h5 with h5 | h5
  · refine key _ (?_ : Contraction M ((emptySlot.relabel φ ψ).insertLeft W g) t.card) h5
    refine ⟨fun ν => ?_, fun ν => norm_one_le, t, ∅, le_rfl, fun ν s => ?_, fun _ => one_mul_P⟩
    · change ‖g ν • ((1 : Matrix n n ℂ) * W)‖ ≤ 1
      rw [one_mul]
      exact hgW ν
    · change g ν • ((1 : Matrix n n ℂ) * W) * M.P s = M.P (s ∆ t) * g ν • ((1 : Matrix n n ℂ) * W)
      rw [one_mul]
      exact hgP ν s
  · refine key _ (?_ : Contraction M ((emptySlot.relabel φ ψ).insertRight W g) t.card) h5
    refine ⟨fun ν => norm_one_le, fun ν => ?_, ∅, t, (zero_add _).le, fun _ => one_mul_P,
      fun ν s => ?_⟩
    · change ‖g ν • (W * (1 : Matrix n n ℂ))‖ ≤ 1
      rw [mul_one]
      exact hgW ν
    · change g ν • (W * (1 : Matrix n n ℂ)) * M.P s = M.P (s ∆ t) * g ν • (W * (1 : Matrix n n ℂ))
      rw [mul_one]
      exact hgP ν s

end SharedBath.FieldWeight
