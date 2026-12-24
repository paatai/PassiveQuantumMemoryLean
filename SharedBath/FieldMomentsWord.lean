import SharedBath.FieldWord

/-!
# Words of contractions and their syndrome distributions

The words in this file are products of heat kernels `E` with contractions between them. A word is
described by a list of slots `v` and a list of numbers `ts`, where the slot number `i` flips at most
`ts i` checks: `List.Forall₂ (fun S t => S.Plain M 1 t) v ts`.

* Relabelings of the levels do not change these bounds, and an insertion of a contraction that flips
  at most `k` checks increases `ts.sum` by `k` (`exists_plain_of_inserted`).
* `norm_trace_mul_word_le` is Hölder's inequality for a word and a further operator.
* `WordWindow` is the window bound for all words of a fixed length. It implies that the syndrome
  distribution of a word is an admissible weight, up to a normalization
  (`admissible_of_wordWindow`), even if the word is followed by an operator `Y` that commutes with
  the checks.
* Hence the trace of a word times `Y` is small if `Y` vanishes outside a set of syndromes that has a
  small weight for every admissible weight (`norm_trace_word_mul_le_of_window`).
-/

noncomputable section

namespace SharedBath.FieldMoments

open scoped Matrix Kronecker symmDiff Matrix.Norms.L2Operator
open Window

variable {n I Λ Γ O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-! ## Slots -/

section slots

variable {M : SyndromeModel n I Λ Γ} {S : Slot n O} {c : ℝ} {t : ℕ}

theorem plain_relabel (h : S.Plain M c t) (φ ψ : O → O) : (S.relabel φ ψ).Plain M c t where
  norm_le _ _ := h.norm_le _ _
  flip := by
    obtain ⟨tL, tR, h1, h2, h3⟩ := h.flip
    exact ⟨tL, tR, h1, fun ν s => h2 _ s, fun ν s => h3 _ s⟩

theorem norm_smul_le_of_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (X : Matrix n n ℂ) : ‖z • X‖ ≤ ‖X‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz

variable {W : Matrix n n ℂ} {m : Finset I} {k : ℕ} {g : O → ℂ}

theorem plain_insertLeft (h : S.Plain M c t) (hW : ‖W‖ ≤ 1) (hm : m.card ≤ k)
    (hWP : ∀ s, W * M.P s = M.P (s ∆ m) * W) (hg : ∀ ν, ‖g ν‖ ≤ 1) :
    (S.insertLeft W g).Plain M c (t + k) where
  norm_le ν ν' := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h.norm_le ν ν')
    refine (norm_smul_le_of_le_one (hg ν) _).trans ((norm_mul_le _ _).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) hW
  flip := by
    obtain ⟨tL, tR, h1, h2, h3⟩ := h.flip
    refine ⟨m ∆ tL, tR, ?_, fun ν s => ?_, h3⟩
    · have h4 := Finset.card_le_card (symmDiff_le_sup (a := m) (b := tL))
      have h5 := Finset.card_union_le m tL
      simp only [Finset.sup_eq_union] at h4
      omega
    · simp only [Slot.insertLeft]
      rw [smul_mul_assoc, mul_assoc, hWP, ← mul_assoc, h2, mul_assoc, symmDiff_assoc,
        mul_smul_comm]

theorem plain_insertRight (h : S.Plain M c t) (hW : ‖W‖ ≤ 1) (hm : m.card ≤ k)
    (hWP : ∀ s, W * M.P s = M.P (s ∆ m) * W) (hg : ∀ ν, ‖g ν‖ ≤ 1) :
    (S.insertRight W g).Plain M c (t + k) where
  norm_le ν ν' := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (h.norm_le ν ν')
    refine (norm_smul_le_of_le_one (hg ν') _).trans ((norm_mul_le _ _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) hW
  flip := by
    obtain ⟨tL, tR, h1, h2, h3⟩ := h.flip
    refine ⟨tL, tR ∆ m, ?_, h2, fun ν s => ?_⟩
    · have h4 := Finset.card_le_card (symmDiff_le_sup (a := tR) (b := m))
      have h5 := Finset.card_union_le tR m
      simp only [Finset.sup_eq_union] at h4
      omega
    · simp only [Slot.insertRight]
      rw [smul_mul_assoc, mul_assoc, h3, ← mul_assoc, hWP, mul_assoc, symmDiff_assoc,
        mul_smul_comm]

/-- The slot without inserted operators. -/
def trivialSlot (n O : Type) [DecidableEq n] : Slot n O := ⟨fun _ => 1, fun _ => 1⟩

theorem plain_trivialSlot : (trivialSlot n O).Plain M 1 0 where
  norm_le _ _ := (mul_le_of_le_one_left (norm_nonneg _) norm_one_le).trans norm_one_le
  flip := by
    refine ⟨∅, ∅, le_rfl, fun ν s => ?_, fun ν s => ?_⟩ <;>
      simp only [trivialSlot, ← Finset.bot_eq_empty, symmDiff_bot, one_mul, mul_one]

variable [Fintype O] [DecidableEq O]

/-- The norm of a block diagonal matrix is at most the supremum of the norms of its blocks. -/
theorem norm_blockDiagonal_le {L : O → Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ ν, ‖L ν‖ ≤ c) : ‖Matrix.blockDiagonal L‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  have h1 := Matrix.l2_opNorm_mulVec (L ν) (WithLp.toLp 2 fun i => x (i, ν))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  have h3 : ∀ i, (Matrix.blockDiagonal L *ᵥ x.ofLp) (i, ν) = (L ν *ᵥ fun i => x (i, ν)) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h3]
  refine h2.trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL ν) 2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem norm_blockDiagonal_mul_norm_le [Nonempty O] {L R : O → Matrix n n ℂ} {c : ℝ}
    (h : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) :
    ‖Matrix.blockDiagonal L‖ * ‖Matrix.blockDiagonal R‖ ≤ c := by
  obtain ⟨ν, hν⟩ := Finite.exists_max fun ν => ‖L ν‖
  obtain ⟨ν', hν'⟩ := Finite.exists_max fun ν => ‖R ν‖
  exact (mul_le_mul (norm_blockDiagonal_le (norm_nonneg _) hν)
    (norm_blockDiagonal_le (norm_nonneg _) hν') (norm_nonneg _) (norm_nonneg _)).trans (h ν ν')

theorem schatten_op_le [Nonempty O] (h : S.Plain M c t) (p : ℕ)
    (E : Matrix (n × O) (n × O) ℂ) : schatten p (S.op E) ≤ c * schatten p E := by
  refine (schatten_mul_le_right p _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (schatten_mul_le_left p _ _) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (norm_blockDiagonal_mul_norm_le h.norm_le) (schatten_nonneg _ _)

theorem weight_of_plain [Nonempty O] (h : S.Plain M c t) (p : ℕ)
    (E : Matrix (n × O) (n × O) ℂ) : S.Weight p E c := by
  have hc : 0 ≤ c := by
    obtain ⟨ν⟩ := ‹Nonempty O›
    exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (h.norm_le ν ν)
  exact ⟨hc, fun ν ν' => (h.norm_le ν ν').trans (by linarith),
    fun φ ψ => schatten_op_le (plain_relabel h φ ψ) p E⟩

end slots

/-! ## Words -/

section words

variable {M : SyndromeModel n I Λ Γ}

/-- A list that is related to a concatenation splits accordingly. -/
theorem exists_split {α β : Type} {R : α → β → Prop} {w₁ w₂ : List α} {l : List β}
    (h : List.Forall₂ R (w₁ ++ w₂) l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ List.Forall₂ R w₁ l₁ ∧ List.Forall₂ R w₂ l₂ := by
  have h1 := List.forall₂_take w₁.length h
  have h2 := List.forall₂_drop w₁.length h
  rw [List.take_left] at h1
  rw [List.drop_left] at h2
  exact ⟨_, _, (List.take_append_drop w₁.length l).symm, h1, h2⟩

theorem forall₂_plain_relabel : ∀ {w w' : List (Slot n O)} {ts : List ℕ},
    List.Forall₂ (fun S t => S.Plain M 1 t) w ts →
    List.Forall₂ (fun S S' => ∃ φ ψ : O → O, S' = S.relabel φ ψ) w w' →
    List.Forall₂ (fun S t => S.Plain M 1 t) w' ts
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h1', .cons h2 h2' => by
    obtain ⟨φ, ψ, rfl⟩ := h2
    exact .cons (plain_relabel h1 φ ψ) (forall₂_plain_relabel h1' h2')

omit [DecidableEq n] in
theorem length_of_inserted {W : Matrix n n ℂ} {v v' : List (Slot n O)} (hi : Inserted W v v') :
    v'.length = v.length := by
  obtain ⟨w₁, S, w₂, w₁', w₂', φ, ψ, g, rfl, h1, h2, -, h3⟩ := hi
  have h4 := h1.length_eq
  have h5 := h2.length_eq
  rcases h3 with rfl | rfl <;> simp [h4, h5]

/-- An insertion of a contraction that flips at most `k` checks increases the number of flipped
checks of a word at most by `k`. -/
theorem exists_plain_of_inserted {W : Matrix n n ℂ} {m : Finset I} {k : ℕ}
    {v v' : List (Slot n O)} {ts : List ℕ} (h : List.Forall₂ (fun S t => S.Plain M 1 t) v ts)
    (hW : ‖W‖ ≤ 1) (hm : m.card ≤ k) (hWP : ∀ s, W * M.P s = M.P (s ∆ m) * W)
    (hi : Inserted W v v') :
    ∃ ts' : List ℕ, List.Forall₂ (fun S t => S.Plain M 1 t) v' ts' ∧ ts'.sum = ts.sum + k := by
  obtain ⟨w₁, S, w₂, w₁', w₂', φ, ψ, g, rfl, h1, h2, hg, h3⟩ := hi
  obtain ⟨t₁, t₂, rfl, h4, h5⟩ := exists_split h
  obtain ⟨t, t₂, h5', h6, rfl⟩ := List.forall₂_cons_left_iff.1 h5
  refine ⟨t₁ ++ (t + k) :: t₂, ?_, ?_⟩
  · have h7 := forall₂_plain_relabel h4 h1
    have h8 := forall₂_plain_relabel h6 h2
    have h9 := plain_relabel h5' φ ψ
    rcases h3 with rfl | rfl
    · exact List.rel_append h7 (.cons (plain_insertLeft h9 hW hm hWP hg) h8)
    · exact List.rel_append h7 (.cons (plain_insertRight h9 hW hm hWP hg) h8)
  · simp only [List.sum_append, List.sum_cons]
    omega

theorem forall₂_plain_trivial : ∀ N : ℕ, List.Forall₂ (fun S t => S.Plain M 1 t)
    (List.replicate N (trivialSlot n O)) (List.replicate N 0)
  | 0 => .nil
  | N + 1 => .cons plain_trivialSlot (forall₂_plain_trivial N)

variable [Fintype O] [DecidableEq O]

theorem word_cons (E : Matrix (n × O) (n × O) ℂ) (S : Slot n O) (v : List (Slot n O)) :
    word E (S :: v) = S.op E * word E v := by
  simp only [word, List.map_cons, List.prod_cons]

/-- The word without insertions is a power of the heat kernel. -/
theorem word_trivial (E : Matrix (n × O) (n × O) ℂ) (N : ℕ) :
    word E (List.replicate N (trivialSlot n O)) = E ^ N := by
  have h1 : Matrix.blockDiagonal (fun _ : O => (1 : Matrix n n ℂ)) = 1 := Matrix.blockDiagonal_one
  have h2 : (trivialSlot n O).op E = E := by
    rw [Slot.op, trivialSlot]
    simp only [h1, one_mul, mul_one]
  rw [word, List.map_replicate, List.prod_replicate, h2]

theorem forall₂_weight [Nonempty O] (p : ℕ) (E : Matrix (n × O) (n × O) ℂ) :
    ∀ {v : List (Slot n O)} {ts : List ℕ}, List.Forall₂ (fun S t => S.Plain M 1 t) v ts →
      List.Forall₂ (Slot.Weight p E) v (List.replicate v.length 1)
  | _, _, .nil => .nil
  | _, _, .cons h h' => .cons (weight_of_plain h p E) (forall₂_weight p E h')

theorem prod_schatten_op_le [Nonempty O] (p : ℕ) (E : Matrix (n × O) (n × O) ℂ) :
    ∀ {v : List (Slot n O)} {ts : List ℕ}, List.Forall₂ (fun S t => S.Plain M 1 t) v ts →
      ((v.map (Slot.op E)).map (schatten p)).prod ≤ schatten p E ^ v.length
  | _, _, .nil => by simp
  | _, _, .cons h h' => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul ((schatten_op_le h p E).trans_eq (one_mul _)) (prod_schatten_op_le p E h')
      (prod_schatten_nonneg _ _) (schatten_nonneg _ _)

/-- Hölder's inequality for a word of contractions and a further operator. -/
theorem norm_trace_mul_word_le [Nonempty O] {p : ℕ} (E X : Matrix (n × O) (n × O) ℂ)
    {v : List (Slot n O)} {ts : List ℕ} (hv : v.length = 2 ^ (p + 1))
    (h : List.Forall₂ (fun S t => S.Plain M 1 t) v ts) :
    ‖(X * word E v).trace‖ ≤ ‖X‖ * schatten p E ^ 2 ^ (p + 1) := by
  cases h with
  | nil => exact absurd hv.symm (pow_ne_zero _ two_ne_zero)
  | @cons S t v ts h h' =>
    have h1 := norm_trace_prod_le p ((X * S.op E) :: v.map (Slot.op E)) (by simpa using hv)
    rw [List.prod_cons, List.map_cons, List.prod_cons, mul_assoc] at h1
    rw [word_cons, ← hv, List.length_cons, pow_succ', ← mul_assoc ‖X‖]
    refine h1.trans (mul_le_mul ?_ (prod_schatten_op_le p E h') (prod_schatten_nonneg _ _)
      (mul_nonneg (norm_nonneg _) (schatten_nonneg _ _)))
    refine (schatten_mul_le_left p _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (schatten_op_le h p E).trans_eq (one_mul _)

/-- An operator that commutes with the checks is absorbed in the first slot of a word. -/
theorem exists_absorb {v : List (Slot n O)} {ts : List ℕ} (hv : v ≠ [])
    (h : List.Forall₂ (fun S t => S.Plain M 1 t) v ts) {Y : O → Matrix n n ℂ} {y : ℝ}
    (hY : ∀ ν, ‖Y ν‖ ≤ y) (hYP : ∀ ν s, Y ν * M.P s = M.P s * Y ν) :
    ∃ (v' : List (Slot n O)) (ct : List (ℝ × ℕ)), v'.length = v.length ∧
      List.Forall₂ (fun S x => S.Plain M x.1 x.2) v' ct ∧ (ct.map Prod.fst).prod = y ∧
      (ct.map Prod.snd).sum = ts.sum ∧ ∀ E, word E v' = Matrix.blockDiagonal Y * word E v := by
  cases h with
  | nil => exact absurd rfl hv
  | @cons S t v ts h h' =>
    refine ⟨⟨fun ν => Y ν * S.L ν, S.R⟩ :: v, (y, t) :: ts.map fun t => (1, t), rfl,
      .cons ⟨fun ν ν' => ?_, ?_⟩ (List.forall₂_map_right_iff.2 h'), ?_, ?_, fun E => ?_⟩
    · have h1 : ‖Y ν * S.L ν‖ ≤ y * ‖S.L ν‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hY ν) (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_right ((norm_nonneg _).trans (hY ν)) (h.norm_le ν ν')
    · obtain ⟨tL, tR, h1, h2, h3⟩ := h.flip
      refine ⟨tL, tR, h1, fun ν s => ?_, h3⟩
      dsimp only
      rw [mul_assoc, h2, ← mul_assoc, hYP, mul_assoc]
    · simp [Function.comp_def]
    · simp [Function.comp_def]
    · rw [word_cons, word_cons, Slot.op, Slot.op, Matrix.blockDiagonal_mul]
      simp only [mul_assoc]

end words

/-! ## The syndrome distribution of a word -/

section window

variable [DecidableEq O] {M : SyndromeModel n I Λ Γ}

theorem blockDiagonal_sum (Y : O → Matrix n n ℂ) (φ : Finset I → ℂ) (A : Finset (Finset I)) :
    Matrix.blockDiagonal (fun ν => Y ν * ∑ s ∈ A, φ s • M.P s) =
      ∑ s ∈ A, φ s • Matrix.blockDiagonal fun ν => Y ν * M.P s := by
  ext ⟨i, ν⟩ ⟨j, ν'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.blockDiagonal_apply, Finset.mul_sum,
    mul_smul_comm]
  split_ifs
  · rfl
  · simp

variable [Fintype O]

/-- The window bounds hold for all words of length `2 ^ (p + 1)`, up to the factor `1 + η`. -/
def WordWindow (M : SyndromeModel n I Λ Γ) (E : Matrix (n × O) (n × O) ℂ) (p : ℕ)
    (Z T θ η : ℝ) : Prop :=
  ∀ (g : Γ) (v : List (Slot n O)) (ct : List (ℝ × ℕ)), v.length = 2 ^ (p + 1) →
    List.Forall₂ (fun S x => S.Plain M x.1 x.2) v ct → ∀ q, q ⊆ M.syn g →
      ‖(word E v * (M.D (M.syn g \ q) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ ≤
        (1 + η) * ((ct.map Prod.fst).prod * Z *
          Real.exp (-T * (θ * (M.syn g).card - 2 * q.card) + 2 * T * (ct.map Prod.snd).sum))

theorem trace_blockDiagonal_sum_mul {Y : O → Matrix n n ℂ}
    (hYP : ∀ ν s, Y ν * M.P s = M.P s * Y ν) (φ : Finset I → ℂ) (A : Finset (Finset I))
    (X : Matrix (n × O) (n × O) ℂ) :
    (Matrix.blockDiagonal (fun ν => (∑ s ∈ A, φ s • M.P s) * Y ν) * X).trace =
      ∑ s ∈ A, φ s * (X * Matrix.blockDiagonal fun ν => Y ν * M.P s).trace := by
  have h : (fun ν => (∑ s ∈ A, φ s • M.P s) * Y ν) = fun ν => Y ν * ∑ s ∈ A, φ s • M.P s := by
    funext ν
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hYP]
  rw [h, blockDiagonal_sum, Matrix.trace_mul_comm, Finset.mul_sum, Matrix.trace_sum]
  simp only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

/-- The syndrome distribution of a word of contractions, followed by an operator `Y` that commutes
with the checks, is an admissible weight after a normalization. -/
theorem admissible_of_wordWindow [Nonempty O] {E : Matrix (n × O) (n × O) ℂ} {p : ℕ}
    {Z T θ η y : ℝ} (hwin : WordWindow M E p Z T θ η) (hZ : schatten p E ^ 2 ^ (p + 1) = Z)
    (hZ0 : 0 < Z) (hT : 0 < T) (hη : 0 < η) (hy : 0 < y) {v : List (Slot n O)} {ts : List ℕ}
    (hv : v.length = 2 ^ (p + 1)) (h : List.Forall₂ (fun S t => S.Plain M 1 t) v ts)
    {Y : O → Matrix n n ℂ} (hY : ∀ ν, ‖Y ν‖ ≤ y) (hYP : ∀ ν s, Y ν * M.P s = M.P s * Y ν) :
    Admissible M.syn T θ fun s =>
      ‖(word E v * Matrix.blockDiagonal fun ν => Y ν * M.P s).trace‖ /
        ((1 + η) * (y * Real.exp (2 * T * ts.sum) * Z)) := by
  have hN : 0 < (1 + η) * (y * Real.exp (2 * T * ts.sum) * Z) := by positivity
  choose φ hφ hz using fun s => RCLike.exists_norm_eq_mul_self
    (word E v * Matrix.blockDiagonal fun ν => Y ν * M.P s).trace
  have key : ∀ A : Finset (Finset I),
      ∑ s ∈ A, ‖(word E v * Matrix.blockDiagonal fun ν => Y ν * M.P s).trace‖ =
        ‖(Matrix.blockDiagonal (fun ν => (∑ s ∈ A, φ s • M.P s) * Y ν) * word E v).trace‖ := by
    intro A
    rw [trace_blockDiagonal_sum_mul hYP, ← Finset.sum_congr rfl fun s _ => hz s]
    rw [← map_sum, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun s _ => norm_nonneg _)]
  have hY' : ∀ ν, ‖fn M φ * Y ν‖ ≤ y := fun ν =>
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_fn_le M zero_le_one fun s => (hφ s).le)).trans (hY ν))
  have hYP' : ∀ ν s, fn M φ * Y ν * M.P s = M.P s * (fn M φ * Y ν) := fun ν s => by
    have h1 : fn M φ * M.P s = M.P s * fn M φ := by
      simp only [fn, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, M.P_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hst : t = s
      · rw [hst]
      · rw [ite_eq_right hst, ite_eq_right (Ne.symm hst)]
    rw [mul_assoc, hYP, ← mul_assoc, h1, mul_assoc]
  refine ⟨fun s => by positivity, fun s hs => M.P_realizable s fun h0 => hs ?_, ?_, ?_⟩
  · have h1 : (Matrix.blockDiagonal fun ν => Y ν * M.P s) = 0 := by
      simp only [h0, mul_zero]
      exact Matrix.blockDiagonal_zero
    simp only [h1, mul_zero, Matrix.trace_zero, norm_zero, zero_div]
  · rw [← Finset.sum_div, div_le_one hN, key]
    refine (norm_trace_mul_word_le E _ hv h).trans ?_
    rw [hZ]
    have h1 := norm_blockDiagonal_le hy.le hY'
    have h2 : 1 ≤ Real.exp (2 * T * ts.sum) := Real.one_le_exp (by positivity)
    calc _ ≤ y * Z := mul_le_mul_of_nonneg_right h1 hZ0.le
      _ ≤ y * Real.exp (2 * T * ts.sum) * Z :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hy.le h2) hZ0.le
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  · intro g q hq
    have hv0 : v ≠ [] := by
      rintro rfl
      exact absurd hv.symm (pow_ne_zero _ two_ne_zero)
    obtain ⟨v', ct, h1, h2, h3, h4, h5⟩ := exists_absorb hv0 h hY' hYP'
    have h6 := hwin g v' ct (h1.trans hv) h2 q hq
    have h7 : ∑ s with M.syn g \ q ⊆ s, φ s • M.P s = M.D (M.syn g \ q) * fn M φ := by
      rw [D_eq, fn_mul, fn, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    have h8 : (Matrix.blockDiagonal fun ν => M.D (M.syn g \ q) * fn M φ * Y ν) * word E v =
        (M.D (M.syn g \ q) ⊗ₖ (1 : Matrix O O ℂ)) * word E v' := by
      rw [h5, ← mul_assoc, Matrix.kronecker_one, ← Matrix.blockDiagonal_mul]
      simp only [mul_assoc]
    rw [← Finset.sum_div, div_le_iff₀ hN, key, h7, h8, Matrix.trace_mul_comm]
    refine h6.trans_eq ?_
    rw [h3, h4, Real.exp_add]
    ring

/-- The trace of a word of contractions, times an operator `Y` that commutes with the checks and
vanishes on all sectors outside `A`, is small if `A` has a small weight for all admissible
weights. -/
theorem norm_trace_word_mul_le_of_window [Nonempty O] {E : Matrix (n × O) (n × O) ℂ} {p : ℕ}
    {Z T θ η y q : ℝ} (hwin : WordWindow M E p Z T θ η) (hZ : schatten p E ^ 2 ^ (p + 1) = Z)
    (hZ0 : 0 < Z) (hT : 0 < T) (hη : 0 < η) (hy : 0 ≤ y) {A : Finset (Finset I)}
    (hq : ∀ μ, Admissible M.syn T θ μ → ∑ s ∈ A, μ s ≤ q) {v : List (Slot n O)} {ts : List ℕ}
    (hv : v.length = 2 ^ (p + 1)) (h : List.Forall₂ (fun S t => S.Plain M 1 t) v ts)
    {Y : O → Matrix n n ℂ} (hY : ∀ ν, ‖Y ν‖ ≤ y) (hYP : ∀ ν s, Y ν * M.P s = M.P s * Y ν)
    (hYA : ∀ ν s, s ∉ A → Y ν * M.P s = 0) :
    ‖(word E v * Matrix.blockDiagonal Y).trace‖ ≤
      (1 + η) * (y * Real.exp (2 * T * ts.sum) * Z) * q := by
  rcases hy.eq_or_lt with rfl | hy
  · have h1 : Y = 0 := funext fun ν => norm_le_zero_iff.1 (hY ν)
    simp [h1]
  have hN : 0 < (1 + η) * (y * Real.exp (2 * T * ts.sum) * Z) := by positivity
  have h1 := hq _ (admissible_of_wordWindow hwin hZ hZ0 hT hη hy hv h hY hYP)
  rw [← Finset.sum_div, div_le_iff₀ hN, mul_comm] at h1
  refine le_trans ?_ h1
  have h2 : Y = fun ν => Y ν * ∑ s ∈ A, (1 : ℂ) • M.P s := by
    funext ν
    have h3 : Y ν = ∑ s, Y ν * M.P s := by rw [← Finset.mul_sum, M.P_sum, mul_one]
    simp only [one_smul]
    conv_lhs => rw [h3]
    rw [Finset.mul_sum]
    exact (Finset.sum_subset (Finset.subset_univ A) fun s _ hs => hYA ν s hs).symm
  conv_lhs => rw [h2]
  rw [blockDiagonal_sum, Finset.mul_sum, Matrix.trace_sum]
  simp only [one_smul]
  exact norm_sum_le _ _

end window

end SharedBath.FieldMoments
