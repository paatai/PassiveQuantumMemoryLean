import SharedBath.FieldWord

/-!
# Slots and words

Auxiliary facts on the slots and words of `FieldWord.lean`, for the window bound in the presence of
fields.

* The operator norm of a block diagonal matrix is at most the supremum of the norms of its blocks
  (`norm_blockDiagonal_le`). For families of matrices we use the supremum norm.
* A slot has the weight `c` if the products of the norms of its two operators are at most `c`
  (`weight_of_norm_le`). In particular the constant of a `Plain` slot is a weight.
* `Relabeled` and `InsertedSlot` split the relation `Inserted` into its parts. An insertion in a
  concatenation of two lists is an insertion in one of them (`inserted_append`).
* Relabelings do not change the constants of a slot. The insertion of a contraction at most doubles
  the weight, and it keeps a `Plain` slot `Plain`, with more flips.
* `Flips M X t` says that `X` flips the checks in `t`. If the checks in `v` are violated on the
  range of `Y`, then the checks in `v \ t` are violated on the range of `X * Y` (`Flips.D_mul`).
* `norm_trace_word_mul_word_le` and `norm_trace_word_mul_mul_word_le` are forms of Hölder's
  inequality for words.
-/

noncomputable section

namespace SharedBath.FieldWindow

open scoped symmDiff Matrix.Norms.L2Operator
open Window (schatten schatten_nonneg)

variable {n I Λ Γ O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype O]
  [DecidableEq O]

/-! ### Block diagonal matrices -/

/-- The map from families of matrices to block diagonal matrices. -/
def blockHom : (O → Matrix n n ℂ) →⋆ₙₐ[ℂ] Matrix (n × O) (n × O) ℂ where
  toFun := Matrix.blockDiagonal
  map_smul' z L := Matrix.blockDiagonal_smul z L
  map_zero' := Matrix.blockDiagonal_zero
  map_add' := Matrix.blockDiagonal_add
  map_mul' := Matrix.blockDiagonal_mul
  map_star' L := (Matrix.blockDiagonal_conjTranspose L).symm

/-- The norm of a block diagonal matrix is at most the supremum of the norms of its blocks. -/
theorem norm_blockDiagonal_le (L : O → Matrix n n ℂ) : ‖Matrix.blockDiagonal L‖ ≤ ‖L‖ :=
  NonUnitalStarAlgHom.norm_apply_le (blockHom (n := n) (O := O)) L

omit [DecidableEq O] in
/-- The supremum norm of a family is the norm of one of its members. -/
theorem exists_norm_apply_eq [Nonempty O] (L : O → Matrix n n ℂ) : ∃ ν, ‖L ν‖ = ‖L‖ := by
  obtain ⟨ν, hν⟩ := Finite.exists_max fun ν => ‖L ν‖
  exact ⟨ν, le_antisymm (norm_le_pi_norm L ν) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hν)⟩

omit [DecidableEq O] in
/-- The product of the suprema of the norms of two families is bounded by any common bound for the
products of the norms. -/
theorem norm_mul_norm_le [Nonempty O] {L R : O → Matrix n n ℂ} {c : ℝ}
    (h : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) : ‖L‖ * ‖R‖ ≤ c := by
  obtain ⟨ν, hν⟩ := exists_norm_apply_eq L
  obtain ⟨ν', hν'⟩ := exists_norm_apply_eq R
  rw [← hν, ← hν']
  exact h ν ν'

omit [Fintype O] [DecidableEq O] in
/-- A bound for the products of the norms of two families is nonnegative. -/
theorem const_nonneg [Nonempty O] {L R : O → Matrix n n ℂ} {c : ℝ}
    (h : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) : 0 ≤ c := by
  obtain ⟨ν⟩ := ‹Nonempty O›
  exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (h ν ν)

/-- The Schatten norm of a product with block diagonal matrices on both sides. -/
theorem schatten_block_le [Nonempty O] (p : ℕ) {L R : O → Matrix n n ℂ} {c : ℝ}
    (h : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) (G : Matrix (n × O) (n × O) ℂ) :
    schatten p (Matrix.blockDiagonal L * G * Matrix.blockDiagonal R) ≤ c * schatten p G := by
  have h0 := schatten_nonneg p G
  calc schatten p (Matrix.blockDiagonal L * G * Matrix.blockDiagonal R)
      ≤ schatten p (Matrix.blockDiagonal L * G) * ‖Matrix.blockDiagonal R‖ :=
        Window.schatten_mul_le_right p _ _
    _ ≤ ‖L‖ * schatten p G * ‖R‖ := by
        refine mul_le_mul ?_ (norm_blockDiagonal_le R) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) h0)
        exact (Window.schatten_mul_le_left p _ _).trans
          (mul_le_mul_of_nonneg_right (norm_blockDiagonal_le L) h0)
    _ = ‖L‖ * ‖R‖ * schatten p G := by ring
    _ ≤ c * schatten p G := mul_le_mul_of_nonneg_right (norm_mul_norm_le h) h0

/-! ### Bounds for slots -/

section Weight

variable {p : ℕ} {E : Matrix (n × O) (n × O) ℂ} {S : Slot n O} {c : ℝ}

/-- A slot has the weight `c` if the products of the norms of its operators are at most `c`. -/
theorem weight_of_norm_le [Nonempty O] (h : ∀ ν ν', ‖S.L ν‖ * ‖S.R ν'‖ ≤ c) :
    Slot.Weight p E S c where
  nonneg := const_nonneg h
  norm_le ν ν' := by
    have h1 := h ν ν'
    have h2 := mul_nonneg (norm_nonneg (S.L ν)) (norm_nonneg (S.R ν'))
    linarith
  schatten_le φ ψ := schatten_block_le p (L := S.L ∘ φ) (R := S.R ∘ ψ) (fun ν ν' => h _ _) E

/-- The weight of a slot bounds the Schatten norm of the slot. -/
theorem Weight.schatten_op_le (h : Slot.Weight p E S c) :
    schatten p (S.op E) ≤ c * schatten p E := h.schatten_le id id

/-- A relabeling does not change the weight. -/
theorem Weight.relabel (h : Slot.Weight p E S c) (φ ψ : O → O) :
    Slot.Weight p E (S.relabel φ ψ) c where
  nonneg := h.nonneg
  norm_le _ _ := h.norm_le _ _
  schatten_le φ' ψ' := h.schatten_le (φ ∘ φ') (ψ ∘ ψ')

end Weight

/-! ### Words -/

section Word

variable (E : Matrix (n × O) (n × O) ℂ)

theorem word_nil : word E [] = 1 := rfl

theorem word_cons (S : Slot n O) (w : List (Slot n O)) : word E (S :: w) = S.op E * word E w := by
  simp only [word, List.map_cons, List.prod_cons]

theorem word_append (w w' : List (Slot n O)) : word E (w ++ w') = word E w * word E w' := by
  simp only [word, List.map_append, List.prod_append]

theorem word_concat (S : Slot n O) (w : List (Slot n O)) :
    word E (w ++ [S]) = word E w * S.op E := by
  rw [word_append, word_cons, word_nil, mul_one]

end Word

/-! ### Relabelings and insertions in lists -/

section Lists

omit [DecidableEq n] [Fintype O] [DecidableEq O]

/-- A list that is related to a concatenation is a concatenation. -/
theorem forall₂_append_left {α β : Type*} {R : α → β → Prop} {l₂ : List α} :
    ∀ {l₁ : List α} {l : List β}, List.Forall₂ R (l₁ ++ l₂) l →
      ∃ l₁' l₂', l = l₁' ++ l₂' ∧ List.Forall₂ R l₁ l₁' ∧ List.Forall₂ R l₂ l₂'
  | [], l, h => ⟨[], l, rfl, .nil, h⟩
  | a :: l₁, _, .cons (b := b) hab h => by
    obtain ⟨l₁', l₂', rfl, h1, h2⟩ := forall₂_append_left h
    exact ⟨b :: l₁', l₂', rfl, .cons hab h1, h2⟩

/-- The list `w'` arises from `w` by relabelings of the levels in all slots. -/
def Relabeled (w w' : List (Slot n O)) : Prop :=
  List.Forall₂ (fun S S' => ∃ φ ψ : O → O, S' = S.relabel φ ψ) w w'

/-- The slot `S'` arises from `S` by a relabeling and an insertion of `W ⊗ g(ν)` with `|g| ≤ 1`. -/
def InsertedSlot (W : Matrix n n ℂ) (S S' : Slot n O) : Prop :=
  ∃ (φ ψ : O → O) (g : O → ℂ), (∀ ν, ‖g ν‖ ≤ 1) ∧
    (S' = (S.relabel φ ψ).insertLeft W g ∨ S' = (S.relabel φ ψ).insertRight W g)

/-- An insertion in a list, described by the slot that is changed. -/
theorem inserted_iff {W : Matrix n n ℂ} {w w' : List (Slot n O)} :
    Inserted W w w' ↔ ∃ w₁ S w₂ w₁' S' w₂', w = w₁ ++ S :: w₂ ∧ w' = w₁' ++ S' :: w₂' ∧
      Relabeled w₁ w₁' ∧ InsertedSlot W S S' ∧ Relabeled w₂ w₂' := by
  constructor
  · rintro ⟨w₁, S, w₂, w₁', w₂', φ, ψ, g, he, h1, h2, hg, rfl | rfl⟩
    · exact ⟨w₁, S, w₂, w₁', _, w₂', he, rfl, h1, ⟨φ, ψ, g, hg, .inl rfl⟩, h2⟩
    · exact ⟨w₁, S, w₂, w₁', _, w₂', he, rfl, h1, ⟨φ, ψ, g, hg, .inr rfl⟩, h2⟩
  · rintro ⟨w₁, S, w₂, w₁', S', w₂', he, rfl, h1, ⟨φ, ψ, g, hg, rfl | rfl⟩, h2⟩
    · exact ⟨w₁, S, w₂, w₁', w₂', φ, ψ, g, he, h1, h2, hg, .inl rfl⟩
    · exact ⟨w₁, S, w₂, w₁', w₂', φ, ψ, g, he, h1, h2, hg, .inr rfl⟩

/-- An insertion does not change the number of slots. -/
theorem Inserted.length_eq {W : Matrix n n ℂ} {w w' : List (Slot n O)} (h : Inserted W w w') :
    w.length = w'.length := by
  obtain ⟨w₁, S, w₂, w₁', S', w₂', rfl, rfl, h1, -, h2⟩ := inserted_iff.1 h
  simp only [List.length_append, List.length_cons, List.Forall₂.length_eq h1,
    List.Forall₂.length_eq h2]

/-- An insertion in a concatenation of two lists is an insertion in one of them. -/
theorem inserted_append {W : Matrix n n ℂ} {l₁ l₂ v : List (Slot n O)}
    (h : Inserted W (l₁ ++ l₂) v) : ∃ l₁' l₂', v = l₁' ++ l₂' ∧
      ((Inserted W l₁ l₁' ∧ Relabeled l₂ l₂') ∨ (Relabeled l₁ l₁' ∧ Inserted W l₂ l₂')) := by
  obtain ⟨w₁, S, w₂, w₁', S', w₂', he, rfl, h1, hS, h2⟩ := inserted_iff.1 h
  rcases List.append_eq_append_iff.1 he with ⟨as, rfl, rfl⟩ | ⟨bs, rfl, hbs⟩
  · obtain ⟨l₁', as', rfl, h3, h4⟩ := forall₂_append_left h1
    exact ⟨l₁', as' ++ S' :: w₂', List.append_assoc _ _ _,
      .inr ⟨h3, inserted_iff.2 ⟨as, S, w₂, as', S', w₂', rfl, rfl, h4, hS, h2⟩⟩⟩
  · match bs, hbs with
    | [], hbs =>
      obtain rfl : l₂ = S :: w₂ := hbs.symm
      rw [List.append_nil]
      exact ⟨w₁', S' :: w₂', rfl,
        .inr ⟨h1, inserted_iff.2 ⟨[], S, w₂, [], S', w₂', rfl, rfl, .nil, hS, h2⟩⟩⟩
    | T :: bs, hbs =>
      obtain ⟨rfl, rfl⟩ : S = T ∧ w₂ = bs ++ l₂ := by simpa using hbs
      obtain ⟨bs', l₂', rfl, h3, h4⟩ := forall₂_append_left h2
      exact ⟨w₁' ++ S' :: bs', l₂', by simp,
        .inl ⟨inserted_iff.2 ⟨w₁, S, bs, w₁', S', bs', rfl, rfl, h1, hS, h3⟩, h4⟩⟩

/-- An insertion in a list with a distinguished first slot. -/
theorem inserted_cons {W : Matrix n n ℂ} {S : Slot n O} {l v : List (Slot n O)}
    (h : Inserted W (S :: l) v) : ∃ S' l', v = S' :: l' ∧
      ((InsertedSlot W S S' ∧ Relabeled l l') ∨
        ((∃ φ ψ : O → O, S' = S.relabel φ ψ) ∧ Inserted W l l')) := by
  obtain ⟨w₁, T, w₂, w₁', T', w₂', he, rfl, h1, hT, h2⟩ := inserted_iff.1 h
  match w₁, w₁', h1, he with
  | [], [], _, he =>
    obtain ⟨rfl, rfl⟩ : S = T ∧ l = w₂ := by simpa using he
    exact ⟨T', w₂', rfl, .inl ⟨hT, h2⟩⟩
  | A :: w₁, A' :: w₁', .cons hA h1, he =>
    obtain ⟨rfl, rfl⟩ : S = A ∧ l = w₁ ++ T :: w₂ := by simpa using he
    exact ⟨A', w₁' ++ T' :: w₂', rfl,
      .inr ⟨hA, inserted_iff.2 ⟨w₁, T, w₂, w₁', T', w₂', rfl, rfl, h1, hT, h2⟩⟩⟩

end Lists

/-! ### Flips -/

section Flips

/-- The operator `X` flips the checks in `t`. -/
def Flips (M : SyndromeModel n I Λ Γ) (X : Matrix n n ℂ) (t : Finset I) : Prop :=
  ∀ s, X * M.P s = M.P (s ∆ t) * X

variable {M : SyndromeModel n I Λ Γ} {X Y : Matrix n n ℂ} {t t' v v' : Finset I}

/-- The checks that are flipped by a product. -/
theorem Flips.mul (hX : Flips M X t) (hY : Flips M Y t') : Flips M (X * Y) (t' ∆ t) := fun s => by
  rw [mul_assoc, hY s, ← mul_assoc, hX, mul_assoc, symmDiff_assoc]

/-- A scalar factor does not change the checks that are flipped. -/
theorem Flips.smul (hX : Flips M X t) (z : ℂ) : Flips M (z • X) t := fun s => by
  rw [smul_mul_assoc, hX s, mul_smul_comm]

/-- An operator that flips the checks in `t` shifts a function of the syndrome by `t`. -/
theorem Flips.mul_fn (hX : Flips M X t) (f : Finset I → ℂ) :
    X * Window.fn M f = (Window.fn M fun s => f (s ∆ t)) * X := by
  simp only [Window.fn, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hX _]
  refine Fintype.sum_equiv (symmDiff_right_involutive t).toPerm _ _ fun s => ?_
  simp [Function.Involutive.toPerm, symmDiff_comm t]

/-- If the checks in `v` are violated on the range of `Y`, and `X` flips the checks in `t`, then the
checks in `v \ t` are violated on the range of `X * Y`. -/
theorem Flips.D_mul (hX : Flips M X t) (hY : M.D v * Y = Y) : M.D (v \ t) * (X * Y) = X * Y := by
  have h : M.D (v \ t) * (X * M.D v) = X * M.D v := by
    rw [Window.D_eq M v, hX.mul_fn, ← mul_assoc, Window.D_eq, Window.fn_mul]
    congr 2
    funext s
    by_cases h' : v ⊆ s ∆ t
    · have h1 : v \ t ⊆ s := fun j hj => by
        have h2 := h' (Finset.mem_sdiff.1 hj).1
        have h3 := (Finset.mem_sdiff.1 hj).2
        simpa [Finset.mem_symmDiff, h3] using h2
      simp [h', h1]
    · simp [h']
  rw [← hY, ← mul_assoc X, ← mul_assoc, h]

/-- If the checks in `v` are violated on the range of `Y`, then this also holds after the projection
onto the complement of the range of `D v'`. -/
theorem D_mul_one_sub_D_mul (hY : M.D v * Y = Y) :
    M.D v * ((1 - M.D v') * Y) = (1 - M.D v') * Y := by
  have h : M.D v * (1 - M.D v') = (1 - M.D v') * M.D v := by
    rw [mul_sub, sub_mul, mul_one, one_mul, Window.D_eq, Window.D_eq, Window.fn_comm]
  rw [← mul_assoc, h, mul_assoc, hY]

end Flips

/-! ### Constants after relabelings and insertions -/

section Constants

variable {p : ℕ} {E : Matrix (n × O) (n × O) ℂ} {W : Matrix n n ℂ} {S S' : Slot n O} {c : ℝ}
  {t h : ℕ} {M : SyndromeModel n I Λ Γ}

omit [Fintype O] [DecidableEq O] in
/-- The insertion of a contraction does not increase the products of the norms. -/
theorem InsertedSlot.norm_le (hS : InsertedSlot W S S') (hW : ‖W‖ ≤ 1)
    (hc : ∀ ν ν', ‖S.L ν‖ * ‖S.R ν'‖ ≤ c) (ν ν' : O) : ‖S'.L ν‖ * ‖S'.R ν'‖ ≤ c := by
  obtain ⟨φ, ψ, g, hg, rfl | rfl⟩ := hS
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hc (φ ν) (ψ ν'))
    change ‖g ν • (S.L (φ ν) * W)‖ ≤ ‖S.L (φ ν)‖
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hg ν)).trans ((norm_mul_le _ _).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) hW
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hc (φ ν) (ψ ν'))
    change ‖g ν' • (W * S.R (ψ ν'))‖ ≤ ‖S.R (ψ ν')‖
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hg ν')).trans ((norm_mul_le _ _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) hW

/-- The insertion of a contraction at most doubles the weight. -/
theorem InsertedSlot.weight [Nonempty O] (hS : InsertedSlot W S S') (hW : ‖W‖ ≤ 1)
    (hc : Slot.Weight p E S c) : Slot.Weight p E S' (2 * c) :=
  weight_of_norm_le (hS.norm_le hW hc.norm_le)

omit [Fintype O] [DecidableEq O] in
/-- After the insertion of a contraction that flips at most `h` checks, a `Plain` slot is `Plain`
with the same constant and `h` more flips. -/
theorem InsertedSlot.plain {m : Finset I} (hS : InsertedSlot W S S') (hW : ‖W‖ ≤ 1)
    (hWm : Flips M W m) (hm : m.card ≤ h) (hc : Slot.Plain M S c t) :
    Slot.Plain M S' c (t + h) where
  norm_le := hS.norm_le hW hc.norm_le
  flip := by
    obtain ⟨tL, tR, ht, hL, hR⟩ := hc.flip
    have hcard : ∀ t' : Finset I, (m ∆ t').card ≤ m.card + t'.card := fun t' => by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le m t')
      exact symmDiff_le_sup
    obtain ⟨φ, ψ, g, -, rfl | rfl⟩ := hS
    · refine ⟨m ∆ tL, tR, ?_, fun ν => ?_, fun ν => hR (ψ ν)⟩
      · have := hcard tL
        omega
      · exact (Flips.mul (hL (φ ν)) hWm).smul (g ν)
    · refine ⟨tL, tR ∆ m, ?_, fun ν => hL (φ ν), fun ν => ?_⟩
      · have := hcard tR
        rw [symmDiff_comm] at this
        omega
      · exact (Flips.mul hWm (hR (ψ ν))).smul (g ν)

omit [Fintype O] [DecidableEq O] in
/-- A relabeling does not change the constants of a `Plain` slot. -/
theorem Plain.relabel (hc : Slot.Plain M S c t) (φ ψ : O → O) :
    Slot.Plain M (S.relabel φ ψ) c t where
  norm_le _ _ := hc.norm_le _ _
  flip := by
    obtain ⟨tL, tR, ht, hL, hR⟩ := hc.flip
    exact ⟨tL, tR, ht, fun ν => hL (φ ν), fun ν => hR (ψ ν)⟩

variable {w w' : List (Slot n O)} {cs : List ℝ} {ct : List (ℝ × ℕ)}

/-- Relabelings do not change the weights of the slots in a list. -/
theorem Relabeled.weight (hw : Relabeled w w') (hc : List.Forall₂ (Slot.Weight p E) w cs) :
    List.Forall₂ (Slot.Weight p E) w' cs := by
  induction hw generalizing cs with
  | nil => exact hc
  | cons h1 _ ih =>
    obtain ⟨φ, ψ, rfl⟩ := h1
    cases hc with
    | cons h2 h3 => exact .cons (Weight.relabel h2 φ ψ) (ih h3)

omit [Fintype O] [DecidableEq O] in
/-- Relabelings do not change the constants of the `Plain` slots in a list. -/
theorem Relabeled.plain (hw : Relabeled w w')
    (hc : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) w ct) :
    List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) w' ct := by
  induction hw generalizing ct with
  | nil => exact hc
  | cons h1 _ ih =>
    obtain ⟨φ, ψ, rfl⟩ := h1
    cases hc with
    | cons h2 h3 => exact .cons (Plain.relabel h2 φ ψ) (ih h3)

/-- An insertion in a list of slots at most doubles the product of the weights. -/
theorem Inserted.weight [Nonempty O] (hw : Inserted W w w') (hW : ‖W‖ ≤ 1)
    (hc : List.Forall₂ (Slot.Weight p E) w cs) :
    ∃ cs', List.Forall₂ (Slot.Weight p E) w' cs' ∧ cs'.prod = 2 * cs.prod := by
  obtain ⟨w₁, S, w₂, w₁', S', w₂', rfl, rfl, h1, hS, h2⟩ := inserted_iff.1 hw
  obtain ⟨c₁, c₂, rfl, h3, h4⟩ := forall₂_append_left hc
  match c₂, h4 with
  | x :: c₂, .cons h5 h6 =>
    refine ⟨c₁ ++ 2 * x :: c₂, List.rel_append (h1.weight h3)
      (.cons (hS.weight hW h5) (h2.weight h6)), ?_⟩
    simp only [List.prod_append, List.prod_cons]
    ring

omit [Fintype O] [DecidableEq O] in
/-- An insertion in a list of `Plain` slots does not change the product of the constants, and it
adds at most `h` flips. -/
theorem Inserted.plain {m : Finset I} (hw : Inserted W w w') (hW : ‖W‖ ≤ 1) (hWm : Flips M W m)
    (hm : m.card ≤ h) (hc : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) w ct) :
    ∃ ct', List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) w' ct' ∧
      (ct'.map Prod.fst).prod = (ct.map Prod.fst).prod ∧
      (ct'.map Prod.snd).sum = (ct.map Prod.snd).sum + h := by
  obtain ⟨w₁, S, w₂, w₁', S', w₂', rfl, rfl, h1, hS, h2⟩ := inserted_iff.1 hw
  obtain ⟨c₁, c₂, rfl, h3, h4⟩ := forall₂_append_left hc
  match c₂, h4 with
  | x :: c₂, .cons h5 h6 =>
    refine ⟨c₁ ++ (x.1, x.2 + h) :: c₂, List.rel_append (h1.plain h3)
      (.cons (hS.plain hW hWm hm h5) (h2.plain h6)), ?_, ?_⟩
    · simp only [List.map_append, List.map_cons]
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega

/-- The constants of `Plain` slots are weights. -/
theorem weight_of_plain [Nonempty O]
    (hc : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) w ct) :
    List.Forall₂ (Slot.Weight p E) w (ct.map Prod.fst) :=
  List.forall₂_map_right_iff.2 (hc.imp fun _ _ h => weight_of_norm_le h.norm_le)

end Constants

/-! ### Hölder's inequality for words -/

section Holder

variable {p : ℕ} {E : Matrix (n × O) (n × O) ℂ} {w w' : List (Slot n O)} {cs cs' : List ℝ}

/-- The product of the weights of the slots in a list is nonnegative. -/
theorem prod_weight_nonneg (hc : List.Forall₂ (Slot.Weight p E) w cs) : 0 ≤ cs.prod := by
  induction hc with
  | nil => exact zero_le_one
  | cons h _ ih =>
    rw [List.prod_cons]
    exact mul_nonneg h.nonneg ih

/-- The product of the Schatten norms of the slots in a word. -/
theorem prod_schatten_le (hc : List.Forall₂ (Slot.Weight p E) w cs) :
    ((w.map (Slot.op E)).map (schatten p)).prod ≤ cs.prod * schatten p E ^ w.length := by
  induction hc with
  | nil => simp
  | @cons S c w cs h hc ih =>
    have h0 := schatten_nonneg p E
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    calc schatten p (S.op E) * ((w.map (Slot.op E)).map (schatten p)).prod
        ≤ c * schatten p E * (cs.prod * schatten p E ^ w.length) :=
          mul_le_mul (Weight.schatten_op_le h) ih (Window.prod_schatten_nonneg p _)
            (mul_nonneg h.nonneg h0)
      _ = _ := by ring

/-- Hölder's inequality for a word in which one slot is replaced by an arbitrary matrix. -/
theorem norm_trace_word_mul_mul_word_le (hc : List.Forall₂ (Slot.Weight p E) w cs)
    (hc' : List.Forall₂ (Slot.Weight p E) w' cs') (hlen : w.length + w'.length + 1 = 2 ^ (p + 1))
    {X : Matrix (n × O) (n × O) ℂ} {x : ℝ} (hX : schatten p X ≤ x * schatten p E) :
    ‖(word E w * X * word E w').trace‖ ≤
      cs.prod * x * cs'.prod * schatten p E ^ 2 ^ (p + 1) := by
  have h := Window.norm_trace_prod_le p (w.map (Slot.op E) ++ X :: w'.map (Slot.op E))
    (by simp only [List.length_append, List.length_map, List.length_cons]; omega)
  rw [List.prod_append, List.prod_cons, ← mul_assoc, List.map_append, List.map_cons,
    List.prod_append, List.prod_cons] at h
  refine h.trans ?_
  have h1 := prod_schatten_le hc
  have h2 := prod_schatten_le hc'
  have h3 := Window.prod_schatten_nonneg p (w.map (Slot.op E))
  have h4 := Window.prod_schatten_nonneg p (w'.map (Slot.op E))
  have h5 := schatten_nonneg p X
  calc _ ≤ cs.prod * schatten p E ^ w.length *
        (x * schatten p E * (cs'.prod * schatten p E ^ w'.length)) :=
        mul_le_mul h1 (mul_le_mul hX h2 h4 (h5.trans hX)) (mul_nonneg h5 h4) (h3.trans h1)
    _ = _ := by
        rw [← hlen]
        ring

/-- Hölder's inequality for two words with a contraction between them. -/
theorem norm_trace_word_mul_word_le (hc : List.Forall₂ (Slot.Weight p E) w cs)
    (hc' : List.Forall₂ (Slot.Weight p E) w' cs') (hlen : w.length + w'.length = 2 ^ (p + 1))
    {C : Matrix (n × O) (n × O) ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(word E w * C * word E w').trace‖ ≤ cs.prod * cs'.prod * schatten p E ^ 2 ^ (p + 1) := by
  have h := Window.norm_trace_prod_mul_le p hC ((w' ++ w).map (Slot.op E))
    (by simp only [List.length_append, List.length_map]; omega)
  have h1 := prod_schatten_le (w := w' ++ w) (cs := cs' ++ cs) (List.rel_append hc' hc)
  have h2 : (word E w * C * word E w').trace = (((w' ++ w).map (Slot.op E)).prod * C).trace := by
    rw [Matrix.trace_mul_comm, List.map_append, List.prod_append, mul_assoc]
    rfl
  rw [h2]
  refine h.trans (h1.trans_eq ?_)
  rw [List.prod_append, List.length_append, add_comm w'.length, hlen]
  ring

end Holder

end SharedBath.FieldWindow
