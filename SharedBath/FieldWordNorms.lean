import SharedBath.FieldWord

/-!
# Norms, relabelings, and adjoints of words

General facts about the words of heat kernels with insertions that are defined in `FieldWord.lean`.

* `norm_blockDiagonal_mul_le`: the product of the operator norms of two block diagonal matrices is
  attained at a pair of blocks.
* `norm_trace_prod_mul_le`: Hölder's inequality for a word that is followed by a bounded matrix.
* `prod_schatten_le`: the product of the Schatten norms of the slots of a word is at most the
  product of the weights times a power of the Schatten norm of the heat kernel.
* `forall₂_weight_relabel` and `inserted_of_relabel`: a relabeling of all slots does not change the
  weights, and it does not lead to new words with an insertion.
* `adj` is the slot of the adjoint operator. The adjoint of a word is the word of the adjoint slots
  in the reversed order (`word_adj`), and this operation is compatible with weights and insertions.
-/

noncomputable section

namespace SharedBath.FieldWordNorms

open scoped Matrix Matrix.Norms.L2Operator

variable {n O : Type} [Fintype n] [DecidableEq n] [Fintype O] [DecidableEq O]

section Norms

/-- The operator norm of a block diagonal matrix is at most the supremum of the norms of the
blocks. -/
theorem norm_blockDiagonal_le (L : O → Matrix n n ℂ) : ‖Matrix.blockDiagonal L‖ ≤ ‖L‖ := by
  let φ : (O → Matrix n n ℂ) →⋆ₙₐ[ℂ] Matrix (n × O) (n × O) ℂ :=
    { toFun := Matrix.blockDiagonal
      map_smul' := fun c L => Matrix.blockDiagonal_smul c L
      map_zero' := Matrix.blockDiagonal_zero
      map_add' := Matrix.blockDiagonal_add
      map_mul' := fun L L' => Matrix.blockDiagonal_mul L L'
      map_star' := fun L => (Matrix.blockDiagonal_conjTranspose L).symm }
  exact NonUnitalStarAlgHom.norm_apply_le φ L

/-- A bound for all blocks is a bound for the operator norm of a block diagonal matrix. -/
theorem norm_blockDiagonal_le_of_le [Nonempty O] {L : O → Matrix n n ℂ} {C : ℝ}
    (h : ∀ ν, ‖L ν‖ ≤ C) : ‖Matrix.blockDiagonal L‖ ≤ C :=
  (norm_blockDiagonal_le L).trans ((pi_norm_le_iff_of_nonempty _).2 h)

/-- The product of the operator norms of two block diagonal matrices is attained at a pair of
blocks. -/
theorem norm_blockDiagonal_mul_le [Nonempty O] {L R : O → Matrix n n ℂ} {C : ℝ}
    (h : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ C) :
    ‖Matrix.blockDiagonal L‖ * ‖Matrix.blockDiagonal R‖ ≤ C := by
  obtain ⟨ν, hν⟩ := Finite.exists_max fun ν => ‖L ν‖
  obtain ⟨ν', hν'⟩ := Finite.exists_max fun ν => ‖R ν‖
  exact (mul_le_mul (norm_blockDiagonal_le_of_le hν) (norm_blockDiagonal_le_of_le hν')
    (norm_nonneg _) (norm_nonneg _)).trans (h ν ν')

omit [Fintype O] [DecidableEq O] in
/-- Hölder's inequality for a word followed by a bounded matrix. -/
theorem norm_trace_prod_mul_le (p : ℕ) (C : Matrix n n ℂ) (L : List (Matrix n n ℂ))
    (hL : L.length = 2 ^ (p + 1)) :
    ‖(L.prod * C).trace‖ ≤ (L.map (Window.schatten p)).prod * ‖C‖ := by
  match L, hL with
  | [], hL => exact absurd hL.symm (pow_ne_zero _ two_ne_zero)
  | A :: L, hL =>
    have h := Window.norm_trace_prod_le p ((C * A) :: L) (by simpa using hL)
    rw [Matrix.trace_mul_comm, List.prod_cons, ← mul_assoc, ← List.prod_cons]
    refine h.trans ?_
    simp only [List.map_cons, List.prod_cons]
    calc Window.schatten p (C * A) * (L.map (Window.schatten p)).prod
        ≤ ‖C‖ * Window.schatten p A * (L.map (Window.schatten p)).prod :=
          mul_le_mul_of_nonneg_right (Window.schatten_mul_le_left p C A)
            (Window.prod_schatten_nonneg p L)
      _ = _ := by ring

variable {I Λ Γ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]

omit [Fintype O] [DecidableEq O] in
/-- The heat kernel is self-adjoint. -/
theorem heat_isHermitian (M : SyndromeModel n I Λ Γ) (β : ℝ) (p : ℕ) : (heat M β p).IsHermitian :=
  (Window.isHermitian_neg_smul_H M _).exp

omit [Fintype O] [DecidableEq O] in
/-- The partition function is nonnegative. -/
theorem partition_nonneg (M : SyndromeModel n I Λ Γ) (β : ℝ) : 0 ≤ Window.partition M β := by
  rw [← Window.schatten_heat_pow M β 0]
  exact pow_nonneg (Window.schatten_nonneg _ _) _

end Norms

/-- A relation between the elements of two lists splits at every position of the first list. -/
theorem forall₂_append_cons {α β : Type*} {P : α → β → Prop} {v₁ v₂ : List α} {a : α}
    {c : List β} (h : List.Forall₂ P (v₁ ++ a :: v₂) c) :
    ∃ c₁ b c₂, c = c₁ ++ b :: c₂ ∧ List.Forall₂ P v₁ c₁ ∧ P a b ∧ List.Forall₂ P v₂ c₂ := by
  induction v₁ generalizing c with
  | nil =>
    obtain ⟨b, c₂, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h
    exact ⟨[], b, c₂, rfl, .nil, h1, h2⟩
  | cons a' v₁ ih =>
    obtain ⟨b', c', h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h
    obtain ⟨c₁, b, c₂, rfl, h3, h4, h5⟩ := ih h2
    exact ⟨b' :: c₁, b, c₂, rfl, .cons h1 h3, h4, h5⟩

section Word

variable (E : Matrix (n × O) (n × O) ℂ)

theorem word_cons (S : Slot n O) (w : List (Slot n O)) : word E (S :: w) = S.op E * word E w := by
  simp only [word, List.map_cons, List.prod_cons]

theorem word_append (w w' : List (Slot n O)) : word E (w ++ w') = word E w * word E w' := by
  simp only [word, List.map_append, List.prod_append]

variable {E} {p : ℕ}

/-- The product of the weights of the slots of a word is nonnegative. -/
theorem prod_weight_nonneg {v : List (Slot n O)} {c : List ℝ}
    (h : List.Forall₂ (Slot.Weight p E) v c) : 0 ≤ c.prod := by
  induction h with
  | nil => exact zero_le_one
  | cons h _ ih =>
    rw [List.prod_cons]
    exact mul_nonneg h.nonneg ih

/-- The product of the Schatten norms of the slots of a word is at most the product of the weights
times a power of the Schatten norm of the heat kernel. -/
theorem prod_schatten_le {v : List (Slot n O)} {c : List ℝ}
    (h : List.Forall₂ (Slot.Weight p E) v c) :
    ((v.map (Slot.op E)).map (Window.schatten p)).prod ≤
      c.prod * Window.schatten p E ^ v.length := by
  induction h with
  | nil => simp
  | @cons S c v cs h _ ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc Window.schatten p (S.op E) * ((v.map (Slot.op E)).map (Window.schatten p)).prod
        ≤ c * Window.schatten p E * (cs.prod * Window.schatten p E ^ v.length) :=
          mul_le_mul (h.schatten_le id id) ih (Window.prod_schatten_nonneg _ _)
            (mul_nonneg h.nonneg (Window.schatten_nonneg _ _))
      _ = _ := by ring

/-- A relabeling does not change the weight of a slot. -/
theorem weight_relabel {S : Slot n O} {c : ℝ} (h : Slot.Weight p E S c) (φ ψ : O → O) :
    Slot.Weight p E (S.relabel φ ψ) c where
  nonneg := h.nonneg
  norm_le _ _ := h.norm_le _ _
  schatten_le φ' ψ' := h.schatten_le (φ ∘ φ') (ψ ∘ ψ')

/-- A relabeling of all slots does not change the weights. -/
theorem forall₂_weight_relabel {v : List (Slot n O)} {c : List ℝ}
    (h : List.Forall₂ (Slot.Weight p E) v c) (φ ψ : O → O) :
    List.Forall₂ (Slot.Weight p E) (v.map fun S => S.relabel φ ψ) c :=
  List.forall₂_map_left_iff.2 (h.imp fun _ _ h => weight_relabel h φ ψ)

end Word

section Relabel

omit [Fintype n] [DecidableEq n] [Fintype O] [DecidableEq O]

theorem map_relabel_id (v : List (Slot n O)) : (v.map fun S => S.relabel id id) = v :=
  List.map_id v

/-- Two successive relabelings of all slots. -/
theorem map_relabel_relabel (v : List (Slot n O)) (χ φ : O → O) :
    (v.map fun S => S.relabel χ χ).map (fun S => S.relabel φ φ) =
      v.map fun S => S.relabel (χ ∘ φ) (χ ∘ φ) := by
  rw [List.map_map]
  rfl

variable [Fintype n] {W : Matrix n n ℂ} {w w' : List (Slot n O)}

/-- An insertion in a relabeled word is also an insertion in the original word. -/
theorem inserted_of_relabel {φ ψ : O → O}
    (h : Inserted W (w.map fun S => S.relabel φ ψ) w') : Inserted W w w' := by
  obtain ⟨w₁, S, w₂, w₁', w₂', φ', ψ', g, hw, h₁, h₂, hg, hw'⟩ := h
  obtain ⟨a, b, rfl, rfl, hb⟩ := List.map_eq_append_iff.1 hw
  obtain ⟨S₀, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hb
  refine ⟨a, S₀, b, w₁', w₂', φ ∘ φ', ψ ∘ ψ', g, rfl, ?_, ?_, hg, hw'⟩
  · exact (List.forall₂_map_left_iff.1 h₁).imp fun S S' ⟨φ'', ψ'', h⟩ =>
      ⟨φ ∘ φ'', ψ ∘ ψ'', h⟩
  · exact (List.forall₂_map_left_iff.1 h₂).imp fun S S' ⟨φ'', ψ'', h⟩ =>
      ⟨φ ∘ φ'', ψ ∘ ψ'', h⟩

/-- The insertion of `W` on the left of the heat kernel of one slot, where the slots before it are
relabeled and the slots after it are not changed. -/
theorem inserted_insertLeft (W : Matrix n n ℂ) (w₁ : List (Slot n O)) (S : Slot n O)
    (w₂ : List (Slot n O)) (φ ψ χ χ' : O → O) {g : O → ℂ} (hg : ∀ ν, ‖g ν‖ ≤ 1) :
    Inserted W (w₁ ++ S :: w₂)
      (w₁.map (fun S => S.relabel φ ψ) ++ (S.relabel χ χ').insertLeft W g :: w₂) := by
  refine ⟨w₁, S, w₂, _, w₂, χ, χ', g, rfl, ?_, ?_, hg, Or.inl rfl⟩
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun S _ => ⟨φ, ψ, rfl⟩)
  · exact List.forall₂_same.2 fun S _ => ⟨id, id, rfl⟩

/-- A bound for all words that arise from a nonempty word by an insertion is nonnegative. -/
theorem nonneg_of_inserted (hw : w ≠ []) {f : List (Slot n O) → ℂ} {B : ℝ}
    (hB : ∀ w', Inserted W w w' → ‖f w'‖ ≤ B) : 0 ≤ B := by
  obtain ⟨S, w₂, rfl⟩ := List.exists_cons_of_ne_nil hw
  exact (norm_nonneg _).trans (hB _ (inserted_insertLeft W [] S w₂ id id id id
    (g := fun _ => 0) (by simp)))

end Relabel

section Adjoint

/-- The slot of the adjoint operator. -/
def adj (S : Slot n O) : Slot n O := ⟨fun ν => (S.R ν)ᴴ, fun ν => (S.L ν)ᴴ⟩

omit [Fintype n] [DecidableEq n] [Fintype O] [DecidableEq O] in
theorem adj_adj (S : Slot n O) : adj (adj S) = S := by
  simp only [adj, Matrix.conjTranspose_conjTranspose]

variable {E : Matrix (n × O) (n × O) ℂ} {p : ℕ}

omit [DecidableEq n] in
/-- For a self-adjoint `E`, the operator of the adjoint slot is the adjoint operator. -/
theorem op_adj (hE : E.IsHermitian) (S : Slot n O) : (adj S).op E = (S.op E)ᴴ := by
  simp only [Slot.op, adj, Matrix.conjTranspose_mul, Matrix.blockDiagonal_conjTranspose, hE.eq,
    mul_assoc]

/-- The adjoint of a word is the word of the adjoint slots in the reversed order. -/
theorem word_adj (hE : E.IsHermitian) (w : List (Slot n O)) :
    word E (w.map adj).reverse = (word E w)ᴴ := by
  rw [word, word, Matrix.conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
  congr 3
  funext S
  exact op_adj hE S

/-- The adjoint slot has the same weight. -/
theorem weight_adj (hE : E.IsHermitian) {S : Slot n O} {c : ℝ} (h : Slot.Weight p E S c) :
    Slot.Weight p E (adj S) c where
  nonneg := h.nonneg
  norm_le ν ν' := by
    rw [adj, Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose, mul_comm]
    exact h.norm_le ν' ν
  schatten_le φ ψ := by
    have h1 : (adj S).relabel φ ψ = adj (S.relabel ψ φ) := rfl
    rw [h1, op_adj hE, Window.schatten_conjTranspose]
    exact h.schatten_le ψ φ

/-- The adjoint slots in the reversed order have the weights in the reversed order. -/
theorem forall₂_weight_adj (hE : E.IsHermitian) {v : List (Slot n O)} {c : List ℝ}
    (h : List.Forall₂ (Slot.Weight p E) v c) :
    List.Forall₂ (Slot.Weight p E) (v.map adj).reverse c.reverse :=
  List.forall₂_reverse_iff.2 (List.forall₂_map_left_iff.2 (h.imp fun _ _ h => weight_adj hE h))

omit [DecidableEq n] [Fintype O] [DecidableEq O] in
/-- The adjoint of a word with an insertion of a self-adjoint operator is a word with an insertion
in the adjoint word. -/
theorem inserted_adj {W : Matrix n n ℂ} (hW : W.IsHermitian) {w w' : List (Slot n O)}
    (h : Inserted W w w') : Inserted W (w.map adj).reverse (w'.map adj).reverse := by
  obtain ⟨w₁, S, w₂, w₁', w₂', φ, ψ, g, rfl, h₁, h₂, hg, hw'⟩ := h
  have hR : ∀ {a b : List (Slot n O)},
      List.Forall₂ (fun S S' => ∃ φ ψ : O → O, S' = S.relabel φ ψ) a b →
        List.Forall₂ (fun S S' => ∃ φ ψ : O → O, S' = S.relabel φ ψ)
          (a.map adj).reverse (b.map adj).reverse := fun h =>
    List.forall₂_reverse_iff.2 (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (h.imp fun S S' ⟨φ, ψ, h⟩ => ⟨ψ, φ, by rw [h]; rfl⟩)))
  refine ⟨(w₂.map adj).reverse, adj S, (w₁.map adj).reverse, (w₂'.map adj).reverse,
    (w₁'.map adj).reverse, ψ, φ, fun ν => star (g ν), by simp, hR h₂, hR h₁, fun ν => ?_, ?_⟩
  · rw [norm_star]
    exact hg ν
  · rcases hw' with rfl | rfl
    · right
      have h1 : adj ((S.relabel φ ψ).insertLeft W g) =
          ((adj S).relabel ψ φ).insertRight W fun ν => star (g ν) := by
        simp only [adj, Slot.insertLeft, Slot.insertRight, Slot.relabel, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, hW.eq, Function.comp_def]
      simp [h1]
    · left
      have h1 : adj ((S.relabel φ ψ).insertRight W g) =
          ((adj S).relabel ψ φ).insertLeft W fun ν => star (g ν) := by
        simp only [adj, Slot.insertLeft, Slot.insertRight, Slot.relabel, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, hW.eq, Function.comp_def]
      simp [h1]

end Adjoint

end SharedBath.FieldWordNorms
