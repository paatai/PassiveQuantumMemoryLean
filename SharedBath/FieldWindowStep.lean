import SharedBath.FieldWindowSlot

/-!
# The terms of one step of the recursion for words

Let `N = 2 ^ (p + 1)` and `ε = β / N`, let `E = exp (-ε H)` be the heat kernel of a model with
fields, and let `w` be a set of checks. For a word of `m` slots that are `Plain`, followed by the
projection `D v` with `v ⊆ w` and by a word of `N - m` slots with given weights, the statement
`Claim M p E w θ ε m` bounds the trace by the product of the constants, the partition function, and
the factor `decay w θ (m * ε) v τ`. Here `τ` is the number of flips in the first `m` slots.

In the step from `m` to `m + 1` the heat kernel of the last `Plain` slot stands next to a projection
`D v`. It is split into four kinds of terms, and this file bounds each of them, under the assumption
that the claim holds for `m`.

* `Claim.diag_le`: the diagonal block `D v * E * D v`.
* `remainder_le`: a small operator times `E`. This case uses only Hölder's inequality.
* `Claim.bounded_le`: a bounded term `V` of the Hamiltonian, in the form
  `(1 - D v) * V * D v * E`. The operator `V` is moved into the operators of the slot.
* `Claim.field_le`: a term `W ⊗ X` with a field `X`. The norm of `X` is not used, because it depends
  on the cutoff. The field is removed with the estimate `FieldBound`, at the cost of one further
  insertion of a bounded operator somewhere in the word. The claim applies to each of the words with
  an insertion.
-/

noncomputable section

namespace SharedBath.FieldWindow

open scoped Kronecker Matrix.Norms.L2Operator
open Window (schatten schatten_nonneg)
open Matrix (blockDiagonal blockDiagonal_mul)

variable {n I Λ Γ O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype O]
  [DecidableEq O]

/-- The factor `exp (-μ (θ |w| - 2 |w \ v|) + 2 μ τ)` in the bound for a word in which all checks in
`v ⊆ w` are violated between two slots. Here `μ` is the length of the time interval before this
point, and `τ` is the number of flips in this interval. -/
def decay (w : Finset I) (θ μ : ℝ) (v : Finset I) (τ : ℝ) : ℝ :=
  Real.exp (-μ * (θ * w.card - 2 * (w.card - v.card)) + 2 * μ * τ)

/-- The statement that is proved by induction on the number `m` of `Plain` slots: the bound for the
trace of `word E A * D v * word E B`, where the `m` slots of `A` are `Plain` with the constants
`ct`, and the other slots `B` have the weights `cs`. -/
def Claim (M : SyndromeModel n I Λ Γ) (p : ℕ) (E : Matrix (n × O) (n × O) ℂ) (w : Finset I)
    (θ ε : ℝ) (m : ℕ) : Prop :=
  ∀ (A B : List (Slot n O)) (ct : List (ℝ × ℕ)) (cs : List ℝ), A.length = m →
    A.length + B.length = 2 ^ (p + 1) →
    List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct → List.Forall₂ (Slot.Weight p E) B cs →
    ∀ v, v ⊆ w → ‖(word E A * (blockDiagonal fun _ => M.D v) * word E B).trace‖ ≤
      (ct.map Prod.fst).prod * cs.prod * schatten p E ^ 2 ^ (p + 1) *
        decay w θ (m * ε) v (ct.map Prod.snd).sum

section Terms

variable {M : SyndromeModel n I Λ Γ} {p : ℕ} {E : Matrix (n × O) (n × O) ℂ} {w : Finset I}
  {θ ε : ℝ} {m : ℕ} {A B : List (Slot n O)} {ct : List (ℝ × ℕ)} {cs : List ℝ}

/-- The claim for a word with a distinguished slot, if all checks in `v` are violated on the ranges
of the operators on the left side of this slot. -/
theorem Claim.trace_le (hC : Claim M p E w θ ε m) (hAm : A.length = m)
    (hlen : A.length + B.length + 1 = 2 ^ (p + 1))
    (hA : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct)
    (hB : List.Forall₂ (Slot.Weight p E) B cs) {S : Slot n O} {x : ℝ} (hS : Slot.Weight p E S x)
    {v : Finset I} (hv : v ⊆ w) (hD : ∀ ν, M.D v * S.L ν = S.L ν) :
    ‖(word E A * S.op E * word E B).trace‖ ≤
      (ct.map Prod.fst).prod * (x * cs.prod) * schatten p E ^ 2 ^ (p + 1) *
        decay w θ (m * ε) v (ct.map Prod.snd).sum := by
  have h := hC A (S :: B) ct (x :: cs) hAm (by simp only [List.length_cons]; omega) hA
    (.cons hS hB) v hv
  have h1 : (blockDiagonal fun _ => M.D v) * S.op E = S.op E := by
    rw [Slot.op, ← mul_assoc, ← mul_assoc, ← blockDiagonal_mul]
    simp only [hD]
  rw [word_cons, mul_assoc (word E A), ← mul_assoc _ (S.op E), h1, ← mul_assoc,
    List.prod_cons] at h
  exact h

/-- The word with the diagonal block of the heat kernel in one slot. -/
theorem Claim.diag_le [Nonempty O] (hC : Claim M p E w θ ε m) (hAm : A.length = m)
    (hlen : A.length + B.length + 1 = 2 ^ (p + 1))
    (hA : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct)
    (hB : List.Forall₂ (Slot.Weight p E) B cs) {L R : O → Matrix n n ℂ} {c : ℝ} {tL : Finset I}
    (hLR : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) (hL : ∀ ν, Flips M (L ν) tL) {v : Finset I} (hv : v ⊆ w)
    {x : ℝ} (hx : 1 / 2 ≤ x)
    (hE : schatten p ((blockDiagonal fun _ => M.D v) * E * blockDiagonal fun _ => M.D v) ≤
      x * schatten p E) :
    ‖(word E A * (blockDiagonal L * ((blockDiagonal fun _ => M.D v) * E *
        blockDiagonal fun _ => M.D v) * blockDiagonal R) * word E B).trace‖ ≤
      (ct.map Prod.fst).prod * (c * x * cs.prod) * schatten p E ^ 2 ^ (p + 1) *
        decay w θ (m * ε) (v \ tL) (ct.map Prod.snd).sum := by
  have hc := const_nonneg hLR
  have hS : Slot.Weight p E (⟨fun ν => L ν * M.D v, fun ν => M.D v * R ν⟩ : Slot n O) (c * x) := by
    refine ⟨by positivity, fun ν ν' => ?_, fun φ ψ => ?_⟩
    · have h1 : ‖L ν * M.D v‖ ≤ ‖L ν‖ := (norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Window.norm_D_le M v))
      have h2 : ‖M.D v * R ν'‖ ≤ ‖R ν'‖ := (norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (Window.norm_D_le M v))
      have h3 := (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans (hLR ν ν')
      refine h3.trans ?_
      nlinarith
    · have h1 := schatten_block_le p (L := L ∘ φ) (R := R ∘ ψ) (fun ν ν' => hLR _ _)
        ((blockDiagonal fun _ => M.D v) * E * blockDiagonal fun _ => M.D v)
      have h2 : ((⟨fun ν => L ν * M.D v, fun ν => M.D v * R ν⟩ : Slot n O).relabel φ ψ).op E =
          blockDiagonal (L ∘ φ) * ((blockDiagonal fun _ => M.D v) * E *
            blockDiagonal fun _ => M.D v) * blockDiagonal (R ∘ ψ) := by
        change blockDiagonal (fun ν => L (φ ν) * M.D v) * E *
          blockDiagonal (fun ν => M.D v * R (ψ ν)) = _
        rw [blockDiagonal_mul, blockDiagonal_mul]
        simp only [mul_assoc]
        rfl
      rw [h2, mul_assoc c]
      exact h1.trans (mul_le_mul_of_nonneg_left hE hc)
  have h := hC.trace_le hAm hlen hA hB hS (Finset.sdiff_subset.trans hv : v \ tL ⊆ w)
    fun ν => (hL ν).D_mul (Window.D_mul_D M v)
  have h1 : (⟨fun ν => L ν * M.D v, fun ν => M.D v * R ν⟩ : Slot n O).op E =
      blockDiagonal L * ((blockDiagonal fun _ => M.D v) * E *
        blockDiagonal fun _ => M.D v) * blockDiagonal R := by
    rw [Slot.op, blockDiagonal_mul, blockDiagonal_mul]
    simp only [mul_assoc]
  rwa [h1] at h

/-- The word with a bounded operator `X` next to the heat kernel of one slot. -/
theorem remainder_le [Nonempty O] (hlen : A.length + B.length + 1 = 2 ^ (p + 1))
    (hA : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct)
    (hB : List.Forall₂ (Slot.Weight p E) B cs) {L R : O → Matrix n n ℂ} {c : ℝ}
    (hLR : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) {X : Matrix (n × O) (n × O) ℂ} {y : ℝ} (hX : ‖X‖ ≤ y) :
    ‖(word E A * (blockDiagonal L * (X * E) * blockDiagonal R) * word E B).trace‖ ≤
      (ct.map Prod.fst).prod * (c * y * cs.prod) * schatten p E ^ 2 ^ (p + 1) := by
  have h1 : schatten p (blockDiagonal L * (X * E) * blockDiagonal R) ≤ c * y * schatten p E := by
    refine (schatten_block_le p hLR _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (const_nonneg hLR)
    exact (Window.schatten_mul_le_left p _ _).trans
      (mul_le_mul_of_nonneg_right hX (schatten_nonneg _ _))
  refine (norm_trace_word_mul_mul_word_le (weight_of_plain hA) hB hlen h1).trans_eq ?_
  ring

/-- The norm of the block of `V` that leads out of the range of `D v`. -/
theorem norm_offDiag_le {V : Matrix n n ℂ} {y : ℝ} (hV : ‖V‖ ≤ y) (v : Finset I) :
    ‖(1 - M.D v) * (V * M.D v)‖ ≤ y := by
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (Window.norm_one_sub_D_le M v)).trans ?_
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (Window.norm_D_le M v)).trans hV

/-- The checks that are still violated after the block of `V` that leads out of the range of `D v`,
and a further operator `X`. -/
theorem D_mul_offDiag {V X : Matrix n n ℂ} {tV tL : Finset I} (hV : Flips M V tV)
    (hX : Flips M X tL) (v : Finset I) :
    M.D ((v \ tV) \ tL) * (X * ((1 - M.D v) * (V * M.D v))) =
      X * ((1 - M.D v) * (V * M.D v)) :=
  hX.D_mul (D_mul_one_sub_D_mul (hV.D_mul (Window.D_mul_D M v)))

/-- The word with a bounded term `V` of the Hamiltonian next to the heat kernel of one slot. -/
theorem Claim.bounded_le [Nonempty O] (hC : Claim M p E w θ ε m) (hAm : A.length = m)
    (hlen : A.length + B.length + 1 = 2 ^ (p + 1))
    (hA : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct)
    (hB : List.Forall₂ (Slot.Weight p E) B cs) {L R : O → Matrix n n ℂ} {c : ℝ} {tL : Finset I}
    (hLR : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) (hL : ∀ ν, Flips M (L ν) tL) {v : Finset I} (hv : v ⊆ w)
    {V : Matrix n n ℂ} {tV : Finset I} {J : ℝ} (hV : Flips M V tV) (hJ : ‖V‖ ≤ J) :
    ‖(word E A * (blockDiagonal L * ((blockDiagonal fun _ => (1 - M.D v) * (V * M.D v)) * E) *
        blockDiagonal R) * word E B).trace‖ ≤
      (ct.map Prod.fst).prod * (c * J * cs.prod) * schatten p E ^ 2 ^ (p + 1) *
        decay w θ (m * ε) ((v \ tV) \ tL) (ct.map Prod.snd).sum := by
  have hS : Slot.Weight p E (⟨fun ν => L ν * ((1 - M.D v) * (V * M.D v)), R⟩ : Slot n O)
      (c * J) := by
    refine weight_of_norm_le fun ν ν' => ?_
    change ‖L ν * ((1 - M.D v) * (V * M.D v))‖ * ‖R ν'‖ ≤ c * J
    have hJ0 : 0 ≤ J := (norm_nonneg _).trans hJ
    calc _ ≤ ‖L ν‖ * J * ‖R ν'‖ := by
          refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (norm_offDiag_le hJ v) (norm_nonneg _)
      _ = ‖L ν‖ * ‖R ν'‖ * J := by ring
      _ ≤ c * J := mul_le_mul_of_nonneg_right (hLR ν ν') hJ0
  have h := hC.trace_le hAm hlen hA hB hS
    ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans hv : (v \ tV) \ tL ⊆ w)
    fun ν => D_mul_offDiag hV (hL ν) v
  have h1 : (⟨fun ν => L ν * ((1 - M.D v) * (V * M.D v)), R⟩ : Slot n O).op E =
      blockDiagonal L * ((blockDiagonal fun _ => (1 - M.D v) * (V * M.D v)) * E) *
        blockDiagonal R := by
    rw [Slot.op, blockDiagonal_mul]
    simp only [mul_assoc]
  rwa [h1] at h

/-- A word that starts with a distinguished slot `S` and is followed by a block diagonal matrix. By
the cyclicity of the trace, the matrix can be merged with the operator on the left side of `S`. -/
theorem Claim.merged_le [Nonempty O] (hC : Claim M p E w θ ε m) (hAm : A.length = m)
    (hlen : A.length + B.length + 1 = 2 ^ (p + 1))
    (hA : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct)
    (hB : List.Forall₂ (Slot.Weight p E) B cs) {L R : O → Matrix n n ℂ} {c : ℝ}
    (hLR : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) {K : Matrix n n ℂ} (hK : ‖K‖ ≤ 1) {v : Finset I}
    (hv : v ⊆ w) (hD : ∀ ν, M.D v * (L ν * K) = L ν * K) {S : Slot n O}
    (hS : ∀ ν ν', ‖S.L ν‖ * ‖S.R ν'‖ ≤ ‖R‖) (χ : O → O) :
    ‖(word E (S :: (B ++ A)) * blockDiagonal fun ν => L (χ ν) * K).trace‖ ≤
      (ct.map Prod.fst).prod * (c * cs.prod) * schatten p E ^ 2 ^ (p + 1) *
        decay w θ (m * ε) v (ct.map Prod.snd).sum := by
  have hS' : Slot.Weight p E (⟨fun ν => L (χ ν) * K * S.L ν, S.R⟩ : Slot n O) c := by
    refine weight_of_norm_le fun ν ν' => ?_
    change ‖L (χ ν) * K * S.L ν‖ * ‖S.R ν'‖ ≤ c
    have h1 : ‖L (χ ν) * K‖ ≤ ‖L‖ := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hK).trans (norm_le_pi_norm L _))
    calc _ ≤ ‖L‖ * ‖S.L ν‖ * ‖S.R ν'‖ := by
          refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖L‖ * (‖S.L ν‖ * ‖S.R ν'‖) := mul_assoc _ _ _
      _ ≤ ‖L‖ * ‖R‖ := mul_le_mul_of_nonneg_left (hS ν ν') (norm_nonneg _)
      _ ≤ c := norm_mul_norm_le hLR
  have h := hC.trace_le hAm hlen hA hB hS' hv fun ν => by
    change M.D v * (L (χ ν) * K * S.L ν) = _
    rw [← mul_assoc, hD]
  have h1 : (⟨fun ν => L (χ ν) * K * S.L ν, S.R⟩ : Slot n O).op E =
      (blockDiagonal fun ν => L (χ ν) * K) * S.op E := by
    rw [Slot.op, Slot.op, blockDiagonal_mul]
    simp only [mul_assoc]
  have h2 : (word E (S :: (B ++ A)) * blockDiagonal fun ν => L (χ ν) * K).trace =
      (word E A * ((blockDiagonal fun ν => L (χ ν) * K) * S.op E) * word E B).trace := by
    rw [word_cons, word_append, ← mul_assoc, mul_assoc (S.op E * word E B),
      Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [h1] at h
  rwa [h2]

omit [Fintype I] [DecidableEq I] in
/-- The factor `decay` is positive. -/
theorem decay_pos (θ μ : ℝ) (v : Finset I) (τ : ℝ) : 0 < decay w θ μ v τ := Real.exp_pos _

omit [Fintype I] [DecidableEq I] in
/-- The factor `decay` is monotone in the number of flips. -/
theorem decay_mono {μ τ τ' : ℝ} (hμ : 0 ≤ μ) (hτ : τ ≤ τ') (v : Finset I) :
    decay w θ μ v τ ≤ decay w θ μ v τ' := by
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hτ hμ
  linarith

/-- The estimate for a field next to a word, for one exponent. For large exponents it is provided by
`norm_trace_field_mul_word_le`. -/
def FieldBound {Λ₂ : Type} (W : Λ₂ → Matrix n n ℂ) (X : Λ₂ → Matrix O O ℂ) (p : ℕ)
    (E : Matrix (n × O) (n × O) ℂ) (J η : ℝ) : Prop :=
  ∀ (v : List (Slot n O)) (c : List ℝ), v.length = 2 ^ (p + 1) →
    List.Forall₂ (Slot.Weight p E) v c →
    ∀ (Y : O → Matrix n n ℂ) (y : ℝ), (∀ ν, ‖Y ν‖ ≤ y) → ∀ (j : Λ₂) (b : ℝ), 0 ≤ b →
      (∀ j' v' (χ : O → O), Inserted (W j') v v' →
        ‖(word E v' * blockDiagonal (Y ∘ χ)).trace‖ ≤ b) →
      ‖(((1 : Matrix n n ℂ) ⊗ₖ X j) * word E v * blockDiagonal Y).trace‖ ≤
        2 * (J + η) * b + η * (c.prod * y * schatten p E ^ 2 ^ (p + 1))

omit [DecidableEq n] in
/-- The cyclicity of the trace, for the product that occurs in `Claim.field_le`. -/
private theorem trace_rotate (a l k x e r b : Matrix n n ℂ) :
    (a * (l * (k * x * e) * r) * b).trace = (x * (e * r * (b * a)) * (l * k)).trace := by
  calc (a * (l * (k * x * e) * r) * b).trace = ((a * l * k) * (x * e * r * b)).trace := by
        simp only [mul_assoc]
    _ = ((x * e * r * b) * (a * l * k)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

/-- The sum of the two terms in `FieldBound`, with the constants of `Claim.field_le`. -/
private theorem field_algebra {P P' Z J c η d l r : ℝ} (h : l * r ≤ c)
    (h0 : 0 ≤ η * (P' * P * Z)) :
    2 * (J + η) * (2 * (P * (c * P') * Z * d)) + η * (r * (P' * P) * l * Z) ≤
      P * (c * P') * Z * (4 * (J + η) * d + η) := by
  have h1 := mul_le_mul_of_nonneg_right h h0
  linarith

/-- The word with a term `W j ⊗ X j` of the Hamiltonian next to the heat kernel of one slot, where
`X j` is a field. The field is removed with `FieldBound`. The further insertion occurs in the
distinguished slot, in a slot of `B`, or in a slot of `A`. In each case the claim applies. -/
theorem Claim.field_le [Nonempty O] {Λ₂ : Type} {W : Λ₂ → Matrix n n ℂ}
    {X : Λ₂ → Matrix O O ℂ} {J η : ℝ} {h : ℕ} (hF : FieldBound W X p E J η)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hW : ∀ j, ‖W j‖ ≤ 1)
    (hflip : ∀ j, ∃ t, t.card ≤ h ∧ Flips M (W j) t) (hC : Claim M p E w θ ε m)
    (hAm : A.length = m) (hlen : A.length + B.length + 1 = 2 ^ (p + 1))
    (hA : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct)
    (hB : List.Forall₂ (Slot.Weight p E) B cs) {L R : O → Matrix n n ℂ} {c : ℝ} {tL : Finset I}
    (hLR : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) (hL : ∀ ν, Flips M (L ν) tL) {v : Finset I} (hv : v ⊆ w)
    (j : Λ₂) {tV : Finset I} (hV : Flips M (W j) tV) :
    ‖(word E A * (blockDiagonal L * ((((1 - M.D v) * (W j * M.D v)) ⊗ₖ X j) * E) *
        blockDiagonal R) * word E B).trace‖ ≤
      (ct.map Prod.fst).prod * (c * cs.prod) * schatten p E ^ 2 ^ (p + 1) *
        (4 * (J + η) * decay w θ (m * ε) ((v \ tV) \ tL) ((ct.map Prod.snd).sum + h) + η) := by
  set K := (1 - M.D v) * (W j * M.D v) with hKdef
  set v₁ := (v \ tV) \ tL with hv₁def
  have hv₁ : v₁ ⊆ w := (Finset.sdiff_subset.trans Finset.sdiff_subset).trans hv
  have hK : ‖K‖ ≤ 1 := norm_offDiag_le (hW j) v
  have hD : ∀ ν, M.D v₁ * (L ν * K) = L ν * K := fun ν => D_mul_offDiag hV (hL ν) v
  have hc := const_nonneg hLR
  have hP : 0 ≤ (ct.map Prod.fst).prod := prod_weight_nonneg (weight_of_plain (p := p) (E := E) hA)
  have hP' : 0 ≤ cs.prod := prod_weight_nonneg hB
  have hz : 0 ≤ schatten p E ^ 2 ^ (p + 1) := pow_nonneg (schatten_nonneg _ _) _
  have hμ : 0 ≤ (m : ℝ) * ε := by positivity
  set Z := schatten p E ^ 2 ^ (p + 1) with hZ
  set P := (ct.map Prod.fst).prod with hPdef
  set τ := (((ct.map Prod.snd).sum : ℕ) : ℝ) with hτ
  have hd0 := (decay_pos (w := w) θ (m * ε) v₁ (τ + h)).le
  have hd1 : decay w θ (m * ε) v₁ τ ≤ decay w θ (m * ε) v₁ (τ + h) :=
    decay_mono hμ (by simp) v₁
  set b := 2 * (P * (c * cs.prod) * Z * decay w θ (m * ε) v₁ (τ + h)) with hb
  have hΦ : 0 ≤ P * (c * cs.prod) * Z := by positivity
  have hb0 : 0 ≤ b := by positivity
  set S₀ : Slot n O := ⟨fun _ => 1, R⟩ with hS₀
  have hS₀n : ∀ ν ν', ‖S₀.L ν‖ * ‖S₀.R ν'‖ ≤ ‖R‖ := fun ν ν' =>
    (mul_le_of_le_one_left (norm_nonneg _) Window.norm_one_le).trans (norm_le_pi_norm R ν')
  have hins : ∀ j' v' (χ : O → O), Inserted (W j') (S₀ :: (B ++ A)) v' →
      ‖(word E v' * blockDiagonal ((fun ν => L ν * K) ∘ χ)).trace‖ ≤ b := by
    intro j' v' χ hv'
    obtain ⟨S', l', rfl, ⟨hS', hl⟩ | ⟨⟨φ, ψ, rfl⟩, hl⟩⟩ := inserted_cons hv'
    · obtain ⟨B', A', rfl, hB', hA'⟩ := forall₂_append_left hl
      have hAl := List.Forall₂.length_eq hA'
      have hBl := List.Forall₂.length_eq hB'
      have h1 := hC.merged_le (A := A') (B := B') (hAl ▸ hAm) (by omega)
        (Relabeled.plain hA' hA) (Relabeled.weight hB' hB) hLR hK hv₁ hD
        (hS'.norm_le (hW j') hS₀n) χ
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hd1 hΦ
      have h3 := mul_nonneg hΦ hd0
      rw [hb]
      linarith
    · have hS' : ∀ ν ν', ‖(S₀.relabel φ ψ).L ν‖ * ‖(S₀.relabel φ ψ).R ν'‖ ≤ ‖R‖ :=
        fun ν ν' => hS₀n (φ ν) (ψ ν')
      obtain ⟨B', A', rfl, ⟨hB', hA'⟩ | ⟨hB', hA'⟩⟩ := inserted_append hl
      · obtain ⟨cs', hcs, hprod⟩ := Inserted.weight hB' (hW j') hB
        have hAl := List.Forall₂.length_eq hA'
        have hBl := Inserted.length_eq hB'
        have h1 := hC.merged_le (A := A') (B := B') (hAl ▸ hAm) (by omega)
          (Relabeled.plain hA' hA) hcs hLR hK hv₁ hD hS' χ
        refine h1.trans ?_
        have h2 := mul_le_mul_of_nonneg_left hd1 hΦ
        rw [hprod, hb]
        linarith
      · obtain ⟨t, ht, hWt⟩ := hflip j'
        obtain ⟨ct', hct, hprod, hsum⟩ := Inserted.plain hA' (hW j') hWt ht hA
        have hAl := Inserted.length_eq hA'
        have hBl := List.Forall₂.length_eq hB'
        have h1 := hC.merged_le (A := A') (B := B') (hAl ▸ hAm) (by omega)
          hct (Relabeled.weight hB' hB) hLR hK hv₁ hD hS' χ
        refine h1.trans ?_
        rw [hprod, hsum, hb, Nat.cast_add]
        have h3 := mul_nonneg hΦ hd0
        linarith
  have hw : List.Forall₂ (Slot.Weight p E) (S₀ :: (B ++ A)) (‖R‖ :: (cs ++ ct.map Prod.fst)) :=
    .cons (weight_of_norm_le hS₀n) (List.rel_append hB (weight_of_plain hA))
  have hY : ∀ ν, ‖L ν * K‖ ≤ ‖L‖ := fun ν => (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hK).trans (norm_le_pi_norm L ν))
  have h1 := hF (S₀ :: (B ++ A)) _
    (by simp only [List.length_cons, List.length_append]; omega) hw (fun ν => L ν * K) ‖L‖ hY j b
    hb0 hins
  have h2 : (word E A * (blockDiagonal L * ((K ⊗ₖ X j) * E) * blockDiagonal R) *
      word E B).trace = (((1 : Matrix n n ℂ) ⊗ₖ X j) * word E (S₀ :: (B ++ A)) *
        blockDiagonal fun ν => L ν * K).trace := by
    have h3 : K ⊗ₖ X j = (blockDiagonal fun _ => K) * ((1 : Matrix n n ℂ) ⊗ₖ X j) := by
      rw [← Matrix.kronecker_one, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    have h4 : S₀.op E = E * blockDiagonal R := by
      have h5 : blockDiagonal S₀.L = 1 := Matrix.blockDiagonal_one
      rw [Slot.op, h5, one_mul]
    rw [word_cons, word_append, h4, h3, blockDiagonal_mul L fun _ => K]
    exact trace_rotate (word E A) (blockDiagonal L) (blockDiagonal fun _ => K)
      ((1 : Matrix n n ℂ) ⊗ₖ X j) E (blockDiagonal R) (word E B)
  rw [h2]
  refine h1.trans ?_
  rw [List.prod_cons, List.prod_append]
  exact field_algebra (norm_mul_norm_le hLR) (by positivity)

end Terms

end SharedBath.FieldWindow
