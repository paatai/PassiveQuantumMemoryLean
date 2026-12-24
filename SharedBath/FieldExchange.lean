import SharedBath.FieldLadder

/-!
# The exchange of ladder operators with words of heat kernels

Let `E = exp (-ε H)` be the heat kernel of `M.withFields F u` for `ε = β / N`, `N = 2 ^ (p + 1)`,
and let `v` be a word of `N` slots. A lowering operator `b s` is moved through the word, slot by
slot. Each step costs a factor `exp (-ε ω)`, relabels the levels in the slot, and creates two
further terms: one insertion of an operator `M.V (inr j)` in the word, with the coefficient
`-ε * u j s`, and a remainder of order `o(ε)`. The sum over the `N` steps gives

* `norm_trace_lower_mul_word_sub_le`: a lowering operator is moved from the left to the right,
* `norm_trace_word_mul_raise_sub_le`: the adjoint statement for a raising operator,
* `norm_trace_field_mul_word_le`: a field next to a word is removed at the cost of one insertion.

For the last bound, the trace is cyclic, so that a ladder operator returns to its original position
with the factor `exp (-β ω)` and with relabeled levels. There are finitely many relabelings, and the
bound follows from the inequality for the relabeling with the largest value
(`norm_le_of_recursion`).
-/

noncomputable section

namespace SharedBath

open scoped Matrix Kronecker Matrix.Norms.L2Operator Topology
open Filter

namespace FieldExchange

open FieldWordNorms FieldLadder

section Scalars

/-- The step of the time tends to zero. -/
theorem tendsto_step {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun p : ℕ => β / 2 ^ (p + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_div_atTop β, Eventually.of_forall fun p => by
      rw [Set.mem_Ioi]
      positivity⟩

/-- The geometric sum of the factors that a ladder operator collects on its way through a word. -/
theorem mul_geom_sum_le {ε ω : ℝ} (hω : 0 < ω) (hε : 0 < ε) (N : ℕ) :
    ε * ∑ i ∈ Finset.range N, Real.exp (-(ε * ω)) ^ i ≤
      (1 - Real.exp (-(ε * ω)) ^ N) * (1 / ω + ε) := by
  set q := Real.exp (-(ε * ω)) with hq
  have h1 : ε ≤ (1 - q) * (1 / ω + ε) := by
    have h2 : q * (ε * ω + 1) ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε * ω))
        (Real.exp_pos (-(ε * ω))).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    have h4 : (1 - q) * (1 / ω + ε) = (1 - q) * (1 + ε * ω) / ω := by
      field_simp
    rw [h4, le_div_iff₀ hω]
    linarith
  have h5 := mul_neg_geom_sum q N
  have h6 : 0 ≤ ∑ i ∈ Finset.range N, q ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg (Real.exp_pos _).le i
  calc ε * ∑ i ∈ Finset.range N, q ^ i
      ≤ (1 - q) * (1 / ω + ε) * ∑ i ∈ Finset.range N, q ^ i := mul_le_mul_of_nonneg_right h1 h6
    _ = (1 - q) * (∑ i ∈ Finset.range N, q ^ i) * (1 / ω + ε) := by ring
    _ = _ := by rw [h5]

/-- Let `a` be a function on a finite set and `0 ≤ q < 1`. If `a x` agrees with `q * a (φ x)` up to
the error `(1 - q) * K₁ + K₂` for all `x`, then `a` is bounded by `K₁ + K₂ / (1 - q)`. -/
theorem norm_le_of_recursion {α : Type} [Finite α] {a : α → ℂ} {φ : α → α} {q K₁ K₂ : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1) (h : ∀ x, ‖a x - (q : ℂ) * a (φ x)‖ ≤ (1 - q) * K₁ + K₂) (x : α) :
    ‖a x‖ ≤ K₁ + K₂ / (1 - q) := by
  have : Nonempty α := ⟨x⟩
  have hq1 : 0 < 1 - q := sub_pos.2 hq
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => ‖a x‖
  refine (hx₀ x).trans ?_
  have h1 := (norm_le_norm_sub_add (a x₀) ((q : ℂ) * a (φ x₀))).trans (add_le_add (h x₀) le_rfl)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0] at h1
  have h2 := mul_le_mul_of_nonneg_left (hx₀ (φ x₀)) hq0
  have h3 : K₁ + K₂ / (1 - q) = ((1 - q) * K₁ + K₂) / (1 - q) := by field_simp
  rw [h3, le_div_iff₀ hq1]
  linarith

end Scalars

/-- An operator `X` is moved through a product of matrices. In each step it collects a factor `q`,
the factor `A a` is replaced by `A' a`, and there is a further term `C a`. -/
theorem norm_trace_exchange_le {m α : Type} [Fintype m] [DecidableEq m] {X T : Matrix m m ℂ}
    {q K : ℝ} (hq : 0 ≤ q) {A A' C : α → Matrix m m ℂ}
    (h : ∀ a, X * A a = (q : ℂ) • (A' a * X) + C a) (v w : List α)
    (hK : ∀ v₁ a v₂, w ++ v = v₁ ++ a :: v₂ →
      ‖((v₁.map A').prod * C a * (v₂.map A).prod * T).trace‖ ≤ K) :
    ‖((w.map A').prod * X * (v.map A).prod * T).trace -
        (q : ℂ) ^ v.length * ((w.map A').prod * (v.map A').prod * X * T).trace‖ ≤
      (∑ i ∈ Finset.range v.length, q ^ i) * K := by
  induction v generalizing w with
  | nil => simp
  | cons a v ih =>
    have h1 := ih (w ++ [a]) (by simpa using hK)
    have h2 := hK w a v rfl
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one] at h1
    have h3 : ((w.map A').prod * X * ((a :: v).map A).prod * T).trace -
        (q : ℂ) ^ (a :: v).length * ((w.map A').prod * ((a :: v).map A').prod * X * T).trace =
          (q : ℂ) * (((w.map A').prod * A' a * X * (v.map A).prod * T).trace -
            (q : ℂ) ^ v.length * ((w.map A').prod * A' a * (v.map A').prod * X * T).trace) +
              ((w.map A').prod * C a * (v.map A).prod * T).trace := by
      have h4 : (w.map A').prod * X * ((a :: v).map A).prod * T =
          (q : ℂ) • ((w.map A').prod * A' a * X * (v.map A).prod * T) +
            (w.map A').prod * C a * (v.map A).prod * T := by
        rw [List.map_cons, List.prod_cons, ← mul_assoc, mul_assoc _ X, h]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [h4, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, List.length_cons, pow_succ',
        List.map_cons, List.prod_cons]
      simp only [mul_assoc]
      ring
    have h5 : (∑ i ∈ Finset.range (a :: v).length, q ^ i) * K =
        q * ((∑ i ∈ Finset.range v.length, q ^ i) * K) + K := by
      rw [List.length_cons, geom_sum_succ]
      ring
    rw [h3, h5]
    refine (norm_add_le _ _).trans (add_le_add ?_ h2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left h1 hq

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

omit [Fintype Λ₁] [Fintype r] in
/-- The further term that arises when a lowering operator is moved past one slot of a word: an
insertion in the word and a small remainder. -/
theorem norm_trace_term_le [Nonempty O] (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O)
    (u : Λ₂ → r → ℝ) (s : r) {p : ℕ} {E R T : Matrix (n × O) (n × O) ℂ} {ε δ B : ℝ} (hε : 0 ≤ ε)
    (hR : ‖R‖ ≤ δ) {v₁ v₂ : List (Slot n O)} {S : Slot n O} {c : List ℝ}
    (hv : (v₁ ++ S :: v₂).length = 2 ^ (p + 1))
    (hc : List.Forall₂ (Slot.Weight p E) (v₁ ++ S :: v₂) c)
    (hB : ∀ j' v', Inserted (M.V (.inr j')) (v₁ ++ S :: v₂) v' → ‖(word E v' * T).trace‖ ≤ B) :
    ‖((v₁.map fun S => (S.relabel (F.up s) (F.up s)).op E).prod *
        (-(ε : ℂ) • ∑ j, (u j s : ℂ) • ((S.relabel (F.up s) id).insertLeft (M.V (.inr j))
            fun ν => (F.comm s ν : ℂ)).op E +
          Matrix.blockDiagonal (S.L ∘ F.up s) * R * E * Matrix.blockDiagonal S.R) *
        (v₂.map (Slot.op E)).prod * T).trace‖ ≤
      ε * ((∑ j, |u j s|) * B) +
        2 * δ * (c.prod * ‖T‖ * Window.schatten p E ^ 2 ^ (p + 1)) := by
  have hz : 0 ≤ Window.schatten p E := Window.schatten_nonneg p E
  have hδ : 0 ≤ δ := (norm_nonneg R).trans hR
  set P := (v₁.map fun S => (S.relabel (F.up s) (F.up s)).op E).prod with hP
  set Q := (v₂.map (Slot.op E)).prod with hQ
  have h1 : ∀ j, ‖(P * ((S.relabel (F.up s) id).insertLeft (M.V (.inr j))
      fun ν => (F.comm s ν : ℂ)).op E * Q * T).trace‖ ≤ B := fun j => by
    have h := hB j _ (inserted_insertLeft (M.V (.inr j)) v₁ S v₂ (F.up s) (F.up s) (F.up s) id
      (g := fun ν => (F.comm s ν : ℂ)) fun ν => by
        rw [Complex.norm_real]
        exact F.abs_comm_le s ν)
    rw [word_append, word_cons, word, word, List.map_map, ← mul_assoc] at h
    exact h
  have h2 : ‖(P * (Matrix.blockDiagonal (S.L ∘ F.up s) * R * E * Matrix.blockDiagonal S.R) * Q *
      T).trace‖ ≤ 2 * δ * (c.prod * ‖T‖ * Window.schatten p E ^ 2 ^ (p + 1)) := by
    obtain ⟨c₁, c₀, c₂, rfl, hc₁, hc₀, hc₂⟩ := forall₂_append_cons hc
    have h3 := norm_trace_prod_mul_le p T ((v₁.map fun S =>
      (S.relabel (F.up s) (F.up s)).op E) ++ (Matrix.blockDiagonal (S.L ∘ F.up s) * R * E *
        Matrix.blockDiagonal S.R) :: v₂.map (Slot.op E)) (by simpa using hv)
    rw [List.prod_append, List.prod_cons, ← mul_assoc, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons] at h3
    refine h3.trans ?_
    have h4 : ((v₁.map fun S => (S.relabel (F.up s) (F.up s)).op E).map
        (Window.schatten p)).prod ≤ c₁.prod * Window.schatten p E ^ v₁.length := by
      have h := prod_schatten_le (forall₂_weight_relabel hc₁ (F.up s) (F.up s))
      simpa only [List.map_map, List.length_map, Function.comp_def] using h
    have h5 := prod_schatten_le hc₂
    have h6 : Window.schatten p (Matrix.blockDiagonal (S.L ∘ F.up s) * R * E *
        Matrix.blockDiagonal S.R) ≤ 2 * c₀ * δ * Window.schatten p E := by
      have h7 : ‖Matrix.blockDiagonal (S.L ∘ F.up s)‖ * ‖Matrix.blockDiagonal S.R‖ ≤ 2 * c₀ :=
        norm_blockDiagonal_mul_le fun ν ν' => hc₀.norm_le _ _
      calc Window.schatten p (Matrix.blockDiagonal (S.L ∘ F.up s) * R * E *
            Matrix.blockDiagonal S.R)
          ≤ ‖Matrix.blockDiagonal (S.L ∘ F.up s) * R‖ * Window.schatten p E *
              ‖Matrix.blockDiagonal S.R‖ :=
            (Window.schatten_mul_le_right p _ _).trans (mul_le_mul_of_nonneg_right
              (Window.schatten_mul_le_left p _ _) (norm_nonneg _))
        _ ≤ ‖Matrix.blockDiagonal (S.L ∘ F.up s)‖ * δ * Window.schatten p E *
              ‖Matrix.blockDiagonal S.R‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hz) (norm_nonneg _)
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
        _ = ‖Matrix.blockDiagonal (S.L ∘ F.up s)‖ * ‖Matrix.blockDiagonal S.R‖ *
              (δ * Window.schatten p E) := by ring
        _ ≤ 2 * c₀ * (δ * Window.schatten p E) :=
            mul_le_mul_of_nonneg_right h7 (mul_nonneg hδ hz)
        _ = _ := by ring
    have hc₁0 := prod_weight_nonneg hc₁
    have hc₂0 := prod_weight_nonneg hc₂
    have hc₀0 := hc₀.nonneg
    calc _ ≤ c₁.prod * Window.schatten p E ^ v₁.length *
          (2 * c₀ * δ * Window.schatten p E * (c₂.prod * Window.schatten p E ^ v₂.length)) *
            ‖T‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h4 (mul_le_mul h6 h5
            (Window.prod_schatten_nonneg _ _) (by positivity)) ?_ (by positivity)) (norm_nonneg _)
          exact mul_nonneg (Window.schatten_nonneg _ _) (Window.prod_schatten_nonneg _ _)
      _ = 2 * δ * ((c₁ ++ c₀ :: c₂).prod * ‖T‖ *
          Window.schatten p E ^ (v₁ ++ S :: v₂).length) := by
          rw [List.prod_append, List.prod_cons, List.length_append, List.length_cons, pow_add,
            pow_succ]
          ring
      _ = _ := by rw [hv]
  have h3 : (P * (-(ε : ℂ) • ∑ j, (u j s : ℂ) • ((S.relabel (F.up s) id).insertLeft (M.V (.inr j))
      fun ν => (F.comm s ν : ℂ)).op E + Matrix.blockDiagonal (S.L ∘ F.up s) * R * E *
        Matrix.blockDiagonal S.R) * Q * T).trace =
      -(ε : ℂ) * ∑ j, (u j s : ℂ) * (P * ((S.relabel (F.up s) id).insertLeft (M.V (.inr j))
        fun ν => (F.comm s ν : ℂ)).op E * Q * T).trace +
      (P * (Matrix.blockDiagonal (S.L ∘ F.up s) * R * E * Matrix.blockDiagonal S.R) * Q *
        T).trace := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Finset.smul_sum]
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hε
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h1 j) (abs_nonneg _)

end FieldExchange

open FieldWordNorms FieldLadder FieldExchange

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- A lowering operator is moved through a word from the left to the right. -/
theorem norm_trace_lower_mul_word_sub_le [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ (s : r) (v : List (Slot n O)) (c : List ℝ), v.length = 2 ^ (p + 1) →
      List.Forall₂ (Slot.Weight p (heat (M.withFields F u) β p)) v c →
      ∀ (T : Matrix (n × O) (n × O) ℂ) (B : ℝ),
        (∀ j' v', Inserted (M.V (.inr j')) v v' →
          ‖(word (heat (M.withFields F u) β p) v' * T).trace‖ ≤ B) →
        ‖(((1 : Matrix n n ℂ) ⊗ₖ F.b s) * word (heat (M.withFields F u) β p) v * T).trace -
          (Real.exp (-(β * F.ω s)) : ℂ) * (word (heat (M.withFields F u) β p)
            (v.map fun S => S.relabel (F.up s) (F.up s)) *
              ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * T).trace‖ ≤
          (1 - Real.exp (-(β * F.ω s))) * (1 / F.ω s + η) * (∑ j', |u j' s|) * B +
            η * (c.prod * ‖T‖ * Window.partition (M.withFields F u) β) := by
  have hη' : 0 < η / (2 * β) := by positivity
  have h1 := (tendsto_step hβ).eventually (eventually_all.2 fun s =>
    eventually_mul_exp_eq (lower_mul_H M F u s) hη')
  have h2 : ∀ᶠ p : ℕ in atTop, β / 2 ^ (p + 1) ≤ η :=
    (((tendsto_step hβ).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hη)).mono
      fun _ h => h.le
  filter_upwards [h1, h2] with p h1 h2 s v c hv hc T B hB
  obtain ⟨R, hR, h⟩ := h1 s
  have hε : 0 < β / 2 ^ (p + 1) := by positivity
  have hZ : Window.schatten p (heat (M.withFields F u) β p) ^ 2 ^ (p + 1) =
      Window.partition (M.withFields F u) β := Window.schatten_heat_pow (M.withFields F u) β p
  have hZ0 := partition_nonneg (M.withFields F u) β
  rw [← heat] at h
  generalize heat (M.withFields F u) β p = E at *
  generalize Window.partition (M.withFields F u) β = Z at *
  have hNε : (2 : ℝ) ^ (p + 1) * (β / 2 ^ (p + 1)) = β := by field_simp
  generalize β / 2 ^ (p + 1) = ε at *
  have hqN : Real.exp (-(ε * F.ω s)) ^ v.length = Real.exp (-(β * F.ω s)) := by
    rw [hv, ← Real.exp_nat_mul, ← hNε]
    congr 1
    push_cast
    ring
  have key := norm_trace_exchange_le (T := T) (Real.exp_pos (-(ε * F.ω s))).le
    (lower_mul_op M F u s h) v [] fun v₁ S v₂ hv' => by
      rw [List.nil_append] at hv'
      subst hv'
      exact norm_trace_term_le M F u s hε.le hR hv hc hB
  have hgeom := mul_geom_sum_le (F.ω_pos s) hε v.length
  have hsum : ∑ i ∈ Finset.range v.length, Real.exp (-(ε * F.ω s)) ^ i ≤ 2 ^ (p + 1) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hε (F.ω_pos s)).le))).trans_eq ?_
    rw [Finset.card_range, hv, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  rw [← Complex.ofReal_pow, hqN] at key
  rw [hqN] at hgeom
  have hvne : v ≠ [] := by
    rintro rfl
    exact pow_ne_zero _ two_ne_zero hv.symm
  have hK₁ : 0 ≤ (∑ j', |u j' s|) * B := by
    rcases isEmpty_or_nonempty Λ₂ with _ | ⟨⟨j⟩⟩
    · simp
    · exact mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (nonneg_of_inserted hvne (hB j))
  have hK₂ : 0 ≤ c.prod * ‖T‖ * Z :=
    mul_nonneg (mul_nonneg (prod_weight_nonneg hc) (norm_nonneg _)) hZ0
  have hq1 : 0 ≤ 1 - Real.exp (-(β * F.ω s)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hβ (F.ω_pos s)).le))
  simp only [List.map_nil, List.prod_nil, one_mul] at key
  rw [word, word, List.map_map]
  refine key.trans ?_
  rw [hZ]
  generalize ∑ i ∈ Finset.range v.length, Real.exp (-(ε * F.ω s)) ^ i = G at *
  generalize (∑ j', |u j' s|) = A at *
  calc G * (ε * (A * B) + 2 * (η / (2 * β) * ε) * (c.prod * ‖T‖ * Z))
      = ε * G * (A * B) + G * ε * (η / β) * (c.prod * ‖T‖ * Z) := by
        field_simp
    _ ≤ (1 - Real.exp (-(β * F.ω s))) * (1 / F.ω s + η) * (A * B) +
          2 ^ (p + 1) * ε * (η / β) * (c.prod * ‖T‖ * Z) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hgeom.trans ?_) hK₁)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsum hε.le) (by positivity)) hK₂)
        exact mul_le_mul_of_nonneg_left (by linarith) hq1
    _ = _ := by
        rw [hNε]
        field_simp

/-- A raising operator is moved through a word from the right to the left. -/
theorem norm_trace_word_mul_raise_sub_le [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ (s : r) (v : List (Slot n O)) (c : List ℝ), v.length = 2 ^ (p + 1) →
      List.Forall₂ (Slot.Weight p (heat (M.withFields F u) β p)) v c →
      ∀ (T : Matrix (n × O) (n × O) ℂ) (B : ℝ),
        (∀ j' v', Inserted (M.V (.inr j')) v v' →
          ‖(word (heat (M.withFields F u) β p) v' * T).trace‖ ≤ B) →
        ‖(word (heat (M.withFields F u) β p) v * ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * T).trace -
          (Real.exp (-(β * F.ω s)) : ℂ) * (((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) *
            word (heat (M.withFields F u) β p)
              (v.map fun S => S.relabel (F.up s) (F.up s)) * T).trace‖ ≤
          (1 - Real.exp (-(β * F.ω s))) * (1 / F.ω s + η) * (∑ j', |u j' s|) * B +
            η * (c.prod * ‖T‖ * Window.partition (M.withFields F u) β) := by
  filter_upwards [norm_trace_lower_mul_word_sub_le M F u hβ hη] with p h s v c hv hc T B hB
  have hE := heat_isHermitian (M.withFields F u) β p
  have h1 := h s (v.map adj).reverse c.reverse (by simpa using hv) (forall₂_weight_adj hE hc) Tᴴ B
    fun j' v' hv' => by
      have h2 := hB j' (v'.map adj).reverse (by
        have h3 := inserted_adj (M.V_hermitian (.inr j')) hv'
        simpa [List.map_reverse, Function.comp_def, adj_adj] using h3)
      rw [word_adj hE] at h2
      rw [← norm_star, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
      exact h2
  have e1 : (((1 : Matrix n n ℂ) ⊗ₖ F.b s) *
      word (heat (M.withFields F u) β p) (v.map adj).reverse * Tᴴ).trace =
        star (word (heat (M.withFields F u) β p) v *
          ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * T).trace := by
    rw [word_adj hE, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have e2 : (word (heat (M.withFields F u) β p)
      ((v.map adj).reverse.map fun S => S.relabel (F.up s) (F.up s)) *
        ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * Tᴴ).trace =
      star (((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * word (heat (M.withFields F u) β p)
        (v.map fun S => S.relabel (F.up s) (F.up s)) * T).trace := by
    have e3 : (v.map adj).reverse.map (fun S => S.relabel (F.up s) (F.up s)) =
        ((v.map fun S => S.relabel (F.up s) (F.up s)).map adj).reverse := by
      rw [List.map_reverse, List.map_map, List.map_map]
      rfl
    rw [e3, word_adj hE, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have e4 : ∀ (a b : ℂ) (x : ℝ), ‖star a - (x : ℂ) * star b‖ = ‖a - (x : ℂ) * b‖ := by
    intro a b x
    rw [← norm_star (a - (x : ℂ) * b), star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
  rwa [e1, e2, e4, List.prod_reverse, Matrix.l2_opNorm_conjTranspose] at h1

namespace FieldExchange

/-- A lowering operator next to a word is removed at the cost of one insertion. The exchange with
the word leads back to the same expression with relabeled levels and a factor `exp (-β ω) < 1`. -/
theorem norm_trace_lower_mul_word_le [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {β η : ℝ}
    (hβ : 0 < β) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ (s : r) (v : List (Slot n O)) (c : List ℝ), v.length = 2 ^ (p + 1) →
      List.Forall₂ (Slot.Weight p (heat (M.withFields F u) β p)) v c →
      ∀ (Y : O → Matrix n n ℂ) (y : ℝ), (∀ ν, ‖Y ν‖ ≤ y) → ∀ B : ℝ,
        (∀ j' v' (χ : O → O), Inserted (M.V (.inr j')) v v' →
          ‖(word (heat (M.withFields F u) β p) v' * Matrix.blockDiagonal (Y ∘ χ)).trace‖ ≤ B) →
        ‖(((1 : Matrix n n ℂ) ⊗ₖ F.b s) * word (heat (M.withFields F u) β p) v *
          Matrix.blockDiagonal Y).trace‖ ≤
          (1 / F.ω s + η) * (∑ j', |u j' s|) * B +
            η * (c.prod * y * Window.partition (M.withFields F u) β) /
              (1 - Real.exp (-(β * F.ω s))) := by
  filter_upwards [norm_trace_lower_mul_word_sub_le M F u hβ hη] with p h s v c hv hc Y y hY B hB
  have hrec := norm_le_of_recursion (φ := fun χ => χ ∘ F.up s)
    (a := fun χ : O → O => (((1 : Matrix n n ℂ) ⊗ₖ F.b s) * word (heat (M.withFields F u) β p)
      (v.map fun S => S.relabel χ χ) * Matrix.blockDiagonal (Y ∘ χ)).trace)
    (K₁ := (1 / F.ω s + η) * (∑ j', |u j' s|) * B)
    (K₂ := η * (c.prod * y * Window.partition (M.withFields F u) β))
    (Real.exp_pos (-(β * F.ω s))).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hβ (F.ω_pos s)))) (fun χ => ?_) id
  · rwa [map_relabel_id, Function.comp_id] at hrec
  · have h1 := h s (v.map fun S => S.relabel χ χ) c (by simpa using hv)
      (forall₂_weight_relabel hc χ χ) (Matrix.blockDiagonal (Y ∘ χ)) B
      fun j' v' hv' => hB j' v' χ (inserted_of_relabel hv')
    rw [map_relabel_relabel, trace_mul_lower_mul, mul_assoc (1 - _), mul_assoc (1 - _)] at h1
    exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_blockDiagonal_le_of_le fun ν => hY _)
        (prod_weight_nonneg hc)) (partition_nonneg _ β)) hη.le) _)

/-- A raising operator next to a word is removed at the cost of one insertion. -/
theorem norm_trace_raise_mul_word_le [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {β η : ℝ}
    (hβ : 0 < β) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ (s : r) (v : List (Slot n O)) (c : List ℝ), v.length = 2 ^ (p + 1) →
      List.Forall₂ (Slot.Weight p (heat (M.withFields F u) β p)) v c →
      ∀ (Y : O → Matrix n n ℂ) (y : ℝ), (∀ ν, ‖Y ν‖ ≤ y) → ∀ B : ℝ,
        (∀ j' v' (χ : O → O), Inserted (M.V (.inr j')) v v' →
          ‖(word (heat (M.withFields F u) β p) v' * Matrix.blockDiagonal (Y ∘ χ)).trace‖ ≤ B) →
        ‖(((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * word (heat (M.withFields F u) β p) v *
          Matrix.blockDiagonal Y).trace‖ ≤
          (1 / F.ω s + η) * (∑ j', |u j' s|) * B +
            η * (c.prod * y * Window.partition (M.withFields F u) β) /
              (1 - Real.exp (-(β * F.ω s))) := by
  filter_upwards [norm_trace_word_mul_raise_sub_le M F u hβ hη] with p h s v c hv hc Y y hY B hB
  have hrec := norm_le_of_recursion (φ := fun χ => χ ∘ F.up s)
    (a := fun χ : O → O => (word (heat (M.withFields F u) β p) (v.map fun S => S.relabel χ χ) *
      ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * Matrix.blockDiagonal ((Y ∘ χ) ∘ F.up s)).trace)
    (K₁ := (1 / F.ω s + η) * (∑ j', |u j' s|) * B)
    (K₂ := η * (c.prod * y * Window.partition (M.withFields F u) β))
    (Real.exp_pos (-(β * F.ω s))).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hβ (F.ω_pos s)))) (fun χ => ?_) id
  · rwa [map_relabel_id, Function.comp_id, ← trace_raise_mul_mul] at hrec
  · have h1 := h s (v.map fun S => S.relabel χ χ) c (by simpa using hv)
      (forall₂_weight_relabel hc χ χ) (Matrix.blockDiagonal ((Y ∘ χ) ∘ F.up s)) B
      fun j' v' hv' => hB j' v' (χ ∘ F.up s) (inserted_of_relabel hv')
    rw [map_relabel_relabel, trace_raise_mul_mul, mul_assoc (1 - _), mul_assoc (1 - _)] at h1
    exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_blockDiagonal_le_of_le fun ν => hY _)
        (prod_weight_nonneg hc)) (partition_nonneg _ β)) hη.le) _)

/-- A field is a sum of ladder operators. -/
theorem trace_field_mul (F : ModeSystem r O) (a : r → ℝ) (A : Matrix (n × O) (n × O) ℂ) :
    (((1 : Matrix n n ℂ) ⊗ₖ F.field a) * A).trace =
      ∑ s, (a s : ℂ) * ((((1 : Matrix n n ℂ) ⊗ₖ F.b s) * A).trace +
        (((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * A).trace) := by
  have h : (1 : Matrix n n ℂ) ⊗ₖ F.field a = ∑ s, (a s : ℂ) •
      ((1 : Matrix n n ℂ) ⊗ₖ F.b s + (1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) := by
    simp only [← Matrix.kronecker_add, ← Matrix.kronecker_smul]
    ext ⟨x, ν⟩ ⟨x', ν'⟩
    simp only [ModeSystem.field, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [h]
  simp only [Finset.sum_mul, smul_mul_assoc, add_mul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul]

end FieldExchange

/-- A field next to a word is removed at the cost of one further insertion in the word. -/
theorem norm_trace_field_mul_word_le [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ (v : List (Slot n O)) (c : List ℝ), v.length = 2 ^ (p + 1) →
      List.Forall₂ (Slot.Weight p (heat (M.withFields F u) β p)) v c →
      ∀ (Y : O → Matrix n n ℂ) (y : ℝ), (∀ ν, ‖Y ν‖ ≤ y) → ∀ (j : Λ₂) (B : ℝ),
        (∀ j' v' (χ : O → O), Inserted (M.V (.inr j')) v v' →
          ‖(word (heat (M.withFields F u) β p) v' * Matrix.blockDiagonal (Y ∘ χ)).trace‖ ≤ B) →
        ‖(((1 : Matrix n n ℂ) ⊗ₖ F.field (u j)) * word (heat (M.withFields F u) β p) v *
          Matrix.blockDiagonal Y).trace‖ ≤
          2 * (∑ s, ∑ j', |u j s * u j' s| / F.ω s + η) * B +
            η * (c.prod * y * Window.partition (M.withFields F u) β) := by
  have hq : ∀ s, Real.exp (-(β * F.ω s)) < 1 := fun s =>
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hβ (F.ω_pos s)))
  have hq' : ∀ s, 0 < 1 - Real.exp (-(β * F.ω s)) := fun s => sub_pos.2 (hq s)
  set A : r → ℝ := fun s => ∑ j', |u j' s| with hA
  have hA0 : ∀ s, 0 ≤ A s := fun s => Finset.sum_nonneg fun j _ => abs_nonneg _
  set D : ℝ := 1 + ∑ j, ∑ s, (|u j s| * A s + 2 * |u j s| / (1 - Real.exp (-(β * F.ω s))))
    with hD
  have hterm1 : ∀ j s, 0 ≤ |u j s| * A s := fun j s => mul_nonneg (abs_nonneg _) (hA0 s)
  have hterm2 : ∀ j s, 0 ≤ 2 * |u j s| / (1 - Real.exp (-(β * F.ω s))) := fun j s =>
    div_nonneg (mul_nonneg two_pos.le (abs_nonneg _)) (hq' s).le
  have hDj : ∀ j, ∑ s, |u j s| * A s + ∑ s, 2 * |u j s| / (1 - Real.exp (-(β * F.ω s))) ≤ D := by
    intro j
    rw [← Finset.sum_add_distrib]
    have h1 := Finset.single_le_sum (f := fun j => ∑ s, (|u j s| * A s +
      2 * |u j s| / (1 - Real.exp (-(β * F.ω s))))) (fun j _ => Finset.sum_nonneg fun s _ =>
        add_nonneg (hterm1 j s) (hterm2 j s)) (Finset.mem_univ j)
    exact h1.trans (by rw [hD]; linarith)
  have hD0 : 0 < D := by
    have h1 : 0 ≤ ∑ j, ∑ s, (|u j s| * A s + 2 * |u j s| / (1 - Real.exp (-(β * F.ω s)))) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
        add_nonneg (hterm1 j s) (hterm2 j s)
    rw [hD]
    linarith
  have hη' : 0 < η / D := div_pos hη hD0
  filter_upwards [norm_trace_lower_mul_word_le M F u hβ hη',
    norm_trace_raise_mul_word_le M F u hβ hη'] with p h1 h2 v c hv hc Y y hY j B hB
  have hZ := partition_nonneg (M.withFields F u) β
  generalize Window.partition (M.withFields F u) β = Z at *
  generalize heat (M.withFields F u) β p = E at *
  have hB0 : 0 ≤ B := nonneg_of_inserted (List.ne_nil_of_length_pos (hv ▸ by positivity))
    fun v' hv' => hB j v' id hv'
  have hy : 0 ≤ y := (norm_nonneg _).trans (hY (Classical.arbitrary O))
  set Q := c.prod * y * Z with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (prod_weight_nonneg hc) hy) hZ
  have h3 := fun s => h1 s v c hv hc Y y hY B hB
  have h4 := fun s => h2 s v c hv hc Y y hY B hB
  simp only [mul_assoc _ (word E v)] at h3 h4 ⊢
  rw [trace_field_mul]
  have h7 : ∀ s, ‖(u j s : ℂ) * ((((1 : Matrix n n ℂ) ⊗ₖ F.b s) *
      (word E v * Matrix.blockDiagonal Y)).trace + (((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) *
        (word E v * Matrix.blockDiagonal Y)).trace)‖ ≤
      2 * (|u j s| * A s / F.ω s) * B + 2 * (η / D) * (|u j s| * A s) * B +
        η / D * (2 * |u j s| / (1 - Real.exp (-(β * F.ω s)))) * Q := by
    intro s
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h3 s) (h4 s)))
      (abs_nonneg _)).trans_eq ?_
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => h7 s).trans ?_)
  have h8 : ∑ s, |u j s| * A s / F.ω s = ∑ s, ∑ j', |u j s * u j' s| / F.ω s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hA, Finset.mul_sum, Finset.sum_div, abs_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h8]
  have h9 : 0 ≤ ∑ s, |u j s| * A s := Finset.sum_nonneg fun s _ => hterm1 j s
  have h10 : 0 ≤ ∑ s, 2 * |u j s| / (1 - Real.exp (-(β * F.ω s))) :=
    Finset.sum_nonneg fun s _ => hterm2 j s
  have h11 : ∀ x, x ≤ D → η / D * x ≤ η := fun x hx => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
    exact mul_le_mul_of_nonneg_left hx hη.le
  have h12 := mul_le_mul_of_nonneg_right (h11 _ (by linarith [hDj j] :
    ∑ s, |u j s| * A s ≤ D)) hB0
  have h13 := mul_le_mul_of_nonneg_right (h11 _ (by linarith [hDj j] :
    ∑ s, 2 * |u j s| / (1 - Real.exp (-(β * F.ω s))) ≤ D)) hQ0
  linarith

end SharedBath
