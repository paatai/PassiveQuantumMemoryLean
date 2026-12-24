import SharedBath.FieldWindowStep

/-!
# The recursion for words

The proof of the claim of `FieldWindowStep.lean` by induction on the number `m` of `Plain` slots.

* The first section contains the inequalities between real numbers. `scalar_diag` and `scalar_flip`
  compare the exponents for `m` and `m + 1` slots, and `scalar_sum` shows that the sum of the
  bounds for all terms of one step does not exceed the bound that is claimed for `m + 1`.
* `heat_mul_D` splits `E * D v`, for a heat kernel `E`, into the diagonal block, a remainder, and
  the terms of the Hamiltonian that flip a check of `v`.
* The structure `StepBounds` collects the three facts on the heat kernel that are used: the bound
  for the diagonal blocks, the splitting with a small remainder, and the estimate for fields. All
  three hold for large exponents.
* `claim_zero` is Hölder's inequality, `claim_succ` is the induction step, and `claim_of_bounds` is
  the result: the claim holds as long as the time interval of the `m` slots has length at most `T`.
-/

noncomputable section

namespace SharedBath.FieldWindow

open scoped Kronecker Matrix.Norms.L2Operator
open Window (schatten schatten_nonneg)
open Matrix (blockDiagonal blockDiagonal_mul)

/-! ### Inequalities between real numbers -/

/-- The exponents for the diagonal block. Here `U`, `V`, `V'` and `V''` are the numbers of checks in
`w`, in `v`, and in the sets that remain after the flips on the right and on the left side of the
last slot. -/
theorem scalar_diag {a κ ε μ U V V' V'' τ t tL tR : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hτ : 0 ≤ τ)
    (h1 : V ≤ V' + tR) (h2 : V' ≤ V'' + tL) (htL : 0 ≤ tL) (ht : tL + tR ≤ t) :
    Real.exp (-ε * ((1 - a) * U - 2 * (U - V'))) *
        Real.exp (-μ * ((1 - a - κ) * U - 2 * (U - V'')) + 2 * μ * τ) ≤
      Real.exp (-(ε * κ * U)) *
        Real.exp (-(μ + ε) * ((1 - a - κ) * U - 2 * (U - V)) + 2 * (μ + ε) * (τ + t)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : ε * (V - V') ≤ ε * t := mul_le_mul_of_nonneg_left (by linarith) hε
  have h4 : μ * (V - V'') ≤ μ * t := mul_le_mul_of_nonneg_left (by linarith) hμ
  have h5 := mul_nonneg hε hτ
  linarith

/-- The exponents for a term of the Hamiltonian that flips at most `h` checks, in a slot with at
most `t` flips. -/
theorem scalar_flip {a κ ε μ U V V' τ t h T : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμT : μ ≤ T)
    (hh : 0 ≤ h) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hU : 0 ≤ U) (hV : V ≤ U) (ht : 0 ≤ t)
    (h1 : V ≤ V' + t + h) (h2 : Real.exp (ε * U) ≤ 2) :
    Real.exp (-μ * ((1 - a - κ) * U - 2 * (U - V')) + 2 * μ * (τ + h)) ≤
      2 * Real.exp (4 * h * T) *
        Real.exp (-(μ + ε) * ((1 - a - κ) * U - 2 * (U - V)) + 2 * (μ + ε) * (τ + t)) := by
  have h3 : Real.exp (-μ * ((1 - a - κ) * U - 2 * (U - V')) + 2 * μ * (τ + h)) ≤
      Real.exp (ε * U) * Real.exp (4 * h * T) *
        Real.exp (-(μ + ε) * ((1 - a - κ) * U - 2 * (U - V)) + 2 * (μ + ε) * (τ + t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : μ * (V - V') ≤ μ * (t + h) := mul_le_mul_of_nonneg_left (by linarith) hμ
    have h5 := mul_nonneg hε hτ
    have h6 := mul_nonneg hε ht
    have h7 := mul_nonneg hε (sub_nonneg.2 hV)
    have h8 : h * μ ≤ h * T := mul_le_mul_of_nonneg_left hμT hh
    have h9 := mul_nonneg (mul_nonneg hε (add_nonneg ha hκ)) hU
    linarith
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- The factor for the diagonal block is at least one half. -/
theorem scalar_half {a ε y U V : ℝ} (hε : 0 ≤ ε) (hy : 0 ≤ y) (ha : 0 ≤ a) (hU : 0 ≤ U)
    (hV : V ≤ U) (h1 : Real.exp (ε * U) ≤ 2) :
    1 / 2 ≤ (1 + y) * Real.exp (-ε * ((1 - a) * U - 2 * (U - V))) := by
  have h2 : Real.exp (-(ε * U)) ≤ Real.exp (-ε * ((1 - a) * U - 2 * (U - V))) := by
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_nonneg hε (mul_nonneg ha hU)
    have h4 := mul_nonneg hε (sub_nonneg.2 hV)
    linarith
  have h3 : 1 / 2 ≤ Real.exp (-(ε * U)) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) h1
  have h4 := (Real.exp_pos (-ε * ((1 - a) * U - 2 * (U - V)))).le
  nlinarith

/-- The factor in the claim is not too small. -/
theorem scalar_one {a κ ε μ U V τ t T : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμT : μ + ε ≤ T)
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hU : 0 ≤ U) (hV : V ≤ U) (ht : 0 ≤ t) :
    1 ≤ Real.exp (T * U) *
      Real.exp (-(μ + ε) * ((1 - a - κ) * U - 2 * (U - V)) + 2 * (μ + ε) * (τ + t)) := by
  rw [← Real.exp_add]
  refine Real.one_le_exp ?_
  have h0 := add_nonneg hμ hε
  have h1 := mul_nonneg h0 (add_nonneg hτ ht)
  have h2 := mul_nonneg h0 (sub_nonneg.2 hV)
  have h3 := mul_nonneg (mul_nonneg h0 (add_nonneg ha hκ)) hU
  have h4 := mul_le_mul_of_nonneg_right hμT hU
  linarith

/-- The sum of the factors for the diagonal block, for the remainder, and for the at most `d * U`
terms of the Hamiltonian that flip a check is at most one. -/
theorem scalar_sum {J κ d U ε η η' x₁ x₂ : ℝ} (hκ : 0 < κ) (hU : 1 ≤ U) (hε : 0 < ε)
    (hκJ : 16 * J * d * x₁ ≤ κ) (h2 : ε * κ * U ≤ 1 / 3) (hη : 0 ≤ η)
    (hη1 : η * (1 + x₂) ≤ κ / 8) (hη2 : d * (η' * (8 * x₁ + x₂)) ≤ κ / 8) :
    (1 + η * ε) * Real.exp (-(ε * κ * U)) + η * ε * x₂ +
      d * U * (ε * (4 * (J + η') * (2 * x₁) + η' * x₂)) ≤ 1 := by
  set x := ε * κ * U with hx
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hx0 : 0 ≤ x := by positivity
  have hxκ : ε * κ ≤ x := le_mul_of_one_le_right (by positivity) hU
  have e4 : Real.exp (-x) ≤ 1 - 3 / 4 * x := by
    have h3 := Real.add_one_le_exp x
    have h4 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 : (1 - 3 / 4 * x) * (x + 1) ≥ 1 := by nlinarith
    have h6 : 0 < Real.exp (-x) := Real.exp_pos _
    have h7 : Real.exp (-x) * (x + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h3 h6.le).trans_eq h4
    have h8 : Real.exp (-x) * (x + 1) ≤ (1 - 3 / 4 * x) * (x + 1) := h7.trans h5
    exact le_of_mul_le_mul_right h8 (by linarith)
  have e5 : (1 + η * ε) * Real.exp (-x) ≤ 1 - 3 / 4 * x + η * ε := by
    have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 0 ≤ η * ε := by positivity
    nlinarith
  have e6 : d * U * (ε * (4 * J * (2 * x₁))) ≤ x / 2 := by
    have : d * U * (ε * (4 * J * (2 * x₁))) = (16 * J * d * x₁) * (ε * U / 2) := by ring
    rw [this]
    refine (mul_le_mul_of_nonneg_right hκJ (by positivity)).trans_eq ?_
    rw [hx]
    ring
  have e7 : η * ε + η * ε * x₂ ≤ x / 8 := by
    have : η * ε + η * ε * x₂ = η * (1 + x₂) * ε := by ring
    rw [this]
    refine (mul_le_mul_of_nonneg_right hη1 hε.le).trans ?_
    linarith
  have e8 : d * U * (ε * (4 * η' * (2 * x₁) + η' * x₂)) ≤ x / 8 := by
    have : d * U * (ε * (4 * η' * (2 * x₁) + η' * x₂)) =
        d * (η' * (8 * x₁ + x₂)) * (ε * U) := by ring
    rw [this]
    refine (mul_le_mul_of_nonneg_right hη2 (by positivity)).trans_eq ?_
    rw [hx]
    ring
  have e9 : d * U * (ε * (4 * (J + η') * (2 * x₁) + η' * x₂)) =
      d * U * (ε * (4 * J * (2 * x₁))) + d * U * (ε * (4 * η' * (2 * x₁) + η' * x₂)) := by ring
  rw [e9]
  linarith

/-! ### The heat kernel next to a projection -/

section Split

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype Λ]

/-- Splitting of `E * D v` into the diagonal block, a remainder, and the terms of the Hamiltonian
that flip a check of `v`. Here `E'` is the inverse of `E`. The remainder is small if `E` is the heat
kernel for the time `ε`, because its second factor is then of higher order in `ε`. -/
theorem heat_mul_D (M : SyndromeModel n I Λ Γ) {E E' : Matrix n n ℂ} (hE : E' * E = 1) (ε : ℂ)
    (v : Finset I) :
    E * M.D v = M.D v * E * M.D v +
      (1 - M.D v) * (E * M.D v * E' - M.D v - ε • (-M.H * M.D v + M.D v * M.H)) * E -
      ∑ ℓ with ¬ Disjoint (M.mask ℓ) v, ε • ((1 - M.D v) * (M.V ℓ * M.D v) * E) := by
  have h1 : ∑ ℓ with ¬ Disjoint (M.mask ℓ) v, ε • ((1 - M.D v) * (M.V ℓ * M.D v) * E) =
      ε • ((1 - M.D v) * M.H * M.D v * E) := by
    rw [Window.one_sub_D_mul_H_mul_D, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Window.one_sub_D_mul_V_mul_D]
    simp only [mul_assoc]
  have h2 := Window.one_sub_D_mul_D M v
  have h3 : (1 - M.D v) * (E * M.D v * E' - M.D v - ε • (-M.H * M.D v + M.D v * M.H)) * E =
      (1 - M.D v) * E * M.D v + ε • ((1 - M.D v) * M.H * M.D v * E) := by
    calc _ = (1 - M.D v) * E * M.D v * (E' * E) - (1 - M.D v) * M.D v * E +
          ε • ((1 - M.D v) * M.H * M.D v * E) - ε • ((1 - M.D v) * M.D v * M.H * E) := by
          simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
            neg_mul, mul_neg, smul_neg, mul_assoc]
          abel
      _ = _ := by rw [hE, h2, mul_one, zero_mul, zero_mul, zero_mul, smul_zero, sub_zero, sub_zero]
  rw [h1, h3, sub_mul, sub_mul, one_mul]
  abel

end Split

/-! ### The induction -/

section Recursion

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

omit [Fintype Λ₁] [Fintype Λ₂] in
/-- The projections of a model with fields are block diagonal. -/
theorem withFields_D (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
    (v : Finset I) : (M.withFields F u).D v = blockDiagonal fun _ => M.D v := by
  rw [← Matrix.kronecker_one, SyndromeModel.D, SyndromeModel.D]
  ext ⟨x, ν⟩ ⟨y, ν'⟩
  simp only [SyndromeModel.withFields, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Finset.sum_mul]

/-- The facts on the heat kernel `E` for the exponent `2 ^ (p + 1)` that are used in the
induction: the bound for the diagonal blocks, the splitting of `E * D v` with a remainder of norm at
most `η * ε`, and the estimate for the fields with the error `η'`. -/
structure StepBounds (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
    (p : ℕ) (E : Matrix (n × O) (n × O) ℂ) (w : Finset I) (J a ε η η' : ℝ) : Prop where
  diag : ∀ v, v ⊆ w →
    schatten p ((blockDiagonal fun _ => M.D v) * E * blockDiagonal fun _ => M.D v) ≤
      (1 + η * ε) * Real.exp (-ε * ((1 - a) * w.card - 2 * (w.card - v.card))) * schatten p E
  split : ∀ v, v ⊆ w → ∃ X : Matrix (n × O) (n × O) ℂ, ‖X‖ ≤ η * ε ∧
    E * (blockDiagonal fun _ => M.D v) =
      (blockDiagonal fun _ => M.D v) * E * (blockDiagonal fun _ => M.D v) + X * E -
        ∑ ℓ with ¬ Disjoint (M.mask ℓ) v, (ε : ℂ) • ((1 - blockDiagonal fun _ => M.D v) *
          ((M.withFields F u).V ℓ * blockDiagonal fun _ => M.D v) * E)
  field : FieldBound (fun j => M.V (.inr j)) (fun j => F.field (u j)) p E J η'

omit [Fintype Λ₁] [Fintype Λ₂] in
/-- Without `Plain` slots the claim is Hölder's inequality. -/
theorem claim_zero (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (p : ℕ) (E : Matrix (n × O) (n × O) ℂ)
    (w : Finset I) (θ ε : ℝ) : Claim M p E w θ ε 0 := by
  intro A B ct cs hA hlen hA' hB v _
  obtain rfl := List.eq_nil_of_length_eq_zero hA
  obtain rfl := List.forall₂_nil_left_iff.1 hA'
  have h1 : ‖(blockDiagonal fun _ => M.D v : Matrix (n × O) (n × O) ℂ)‖ ≤ 1 :=
    (norm_blockDiagonal_le _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun _ => Window.norm_D_le M v)
  have h2 := norm_trace_word_mul_word_le (w := []) (cs := []) .nil hB hlen h1
  simpa [decay] using h2

omit [Fintype n] [Fintype O] in
/-- The complement of a block diagonal projection. -/
theorem one_sub_blockDiagonal (X : Matrix n n ℂ) :
    (1 - blockDiagonal fun _ : O => X) = blockDiagonal fun _ => 1 - X := by
  rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub]
  rfl

omit [Fintype Λ₁] [Fintype Λ₂] in
/-- The word with one term of the Hamiltonian next to the heat kernel of one slot, where the term is
bounded or contains a field. -/
theorem Claim.term_le [Nonempty O] {M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ} {F : ModeSystem r O}
    {u : Λ₂ → r → ℝ} {p : ℕ} {E : Matrix (n × O) (n × O) ℂ} {w : Finset I} {J θ ε η : ℝ}
    {h m : ℕ} (hF : FieldBound (fun j => M.V (.inr j)) (fun j => F.field (u j)) p E J η)
    (hJ : 0 ≤ J) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J)
    (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hC : Claim M p E w θ ε m) {A B : List (Slot n O)} {ct : List (ℝ × ℕ)} {cs : List ℝ}
    (hAm : A.length = m) (hlen : A.length + B.length + 1 = 2 ^ (p + 1))
    (hA : List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) A ct)
    (hB : List.Forall₂ (Slot.Weight p E) B cs) {L R : O → Matrix n n ℂ} {c : ℝ} {tL : Finset I}
    (hLR : ∀ ν ν', ‖L ν‖ * ‖R ν'‖ ≤ c) (hL : ∀ ν, Flips M (L ν) tL) {v : Finset I} (hv : v ⊆ w)
    (ℓ : Λ₁ ⊕ Λ₂) :
    ‖(word E A * (blockDiagonal L * ((1 - blockDiagonal fun _ => M.D v) *
        ((M.withFields F u).V ℓ * blockDiagonal fun _ => M.D v) * E) *
          blockDiagonal R) * word E B).trace‖ ≤
      (ct.map Prod.fst).prod * (c * cs.prod) * schatten p E ^ 2 ^ (p + 1) *
        (4 * (J + η) * decay w θ (m * ε) ((v \ M.mask ℓ) \ tL) ((ct.map Prod.snd).sum + h) +
          η) := by
  have hflip : ∀ ℓ, Flips M (M.V ℓ) (M.mask ℓ) := fun ℓ => M.V_mul_P ℓ
  rcases ℓ with ℓ | j
  · have h1 := hC.bounded_le hAm hlen hA hB hLR hL hv (hflip (.inl ℓ)) (hV ℓ)
    have h2 : (1 - blockDiagonal fun _ : O => M.D v) *
        ((M.withFields F u).V (.inl ℓ) * blockDiagonal fun _ => M.D v) =
          blockDiagonal fun _ => (1 - M.D v) * (M.V (.inl ℓ) * M.D v) := by
      rw [one_sub_blockDiagonal, blockDiagonal_mul (fun _ => 1 - M.D v),
        blockDiagonal_mul (fun _ => M.V (.inl ℓ)), ← Matrix.kronecker_one (M.V (.inl ℓ))]
      rfl
    rw [h2]
    refine h1.trans ?_
    have hc := const_nonneg hLR
    have hP := prod_weight_nonneg (weight_of_plain (p := p) (E := E) hA)
    have hP' := prod_weight_nonneg hB
    have hz : 0 ≤ schatten p E ^ 2 ^ (p + 1) := pow_nonneg (schatten_nonneg _ _) _
    have h3 : decay w θ (m * ε) ((v \ M.mask (.inl ℓ)) \ tL) (ct.map Prod.snd).sum ≤
        decay w θ (m * ε) ((v \ M.mask (.inl ℓ)) \ tL) ((ct.map Prod.snd).sum + h) :=
      decay_mono (by positivity) (by simp) _
    have h4 := (decay_pos (w := w) θ (m * ε) ((v \ M.mask (.inl ℓ)) \ tL)
      ((ct.map Prod.snd).sum + h)).le
    have h5 := mul_le_mul_of_nonneg_left h3 hJ
    have h6 := mul_nonneg hη h4
    have h7 := mul_nonneg hJ h4
    calc _ = (ct.map Prod.fst).prod * (c * cs.prod) * schatten p E ^ 2 ^ (p + 1) *
          (J * decay w θ (m * ε) ((v \ M.mask (.inl ℓ)) \ tL) (ct.map Prod.snd).sum) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h1 := hC.field_le hF hη hε hW (fun j => ⟨_, hmask _, hflip (.inr j)⟩) hAm hlen hA hB hLR hL
      hv j (hflip (.inr j))
    have h2 : (1 - blockDiagonal fun _ : O => M.D v) *
        ((M.withFields F u).V (.inr j) * blockDiagonal fun _ => M.D v) =
          ((1 - M.D v) * (M.V (.inr j) * M.D v)) ⊗ₖ F.field (u j) := by
      change (1 - blockDiagonal fun _ : O => M.D v) *
        ((M.V (.inr j) ⊗ₖ F.field (u j)) * blockDiagonal fun _ => M.D v) = _
      rw [one_sub_blockDiagonal, ← Matrix.kronecker_one, ← Matrix.kronecker_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
    rw [h2]
    exact h1

omit [DecidableEq n] in
/-- The trace of a product in which one factor is split into three parts. -/
theorem norm_trace_split_le {Λ : Type} (s : Finset Λ) (a l r b D X : Matrix n n ℂ)
    (G : Λ → Matrix n n ℂ) {ε x y z : ℝ} (hε : 0 ≤ ε) (hD : ‖(a * (l * D * r) * b).trace‖ ≤ x)
    (hX : ‖(a * (l * X * r) * b).trace‖ ≤ y)
    (hG : ∀ ℓ ∈ s, ‖(a * (l * G ℓ * r) * b).trace‖ ≤ z) :
    ‖(a * (l * (D + X - ∑ ℓ ∈ s, (ε : ℂ) • G ℓ) * r) * b).trace‖ ≤ x + y + s.card * (ε * z) := by
  have h1 : a * (l * (D + X - ∑ ℓ ∈ s, (ε : ℂ) • G ℓ) * r) * b =
      a * (l * D * r) * b + a * (l * X * r) * b -
        ∑ ℓ ∈ s, (ε : ℂ) • (a * (l * G ℓ * r) * b) := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
  rw [h1, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sum]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hD hX)) ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε * z) fun ℓ hℓ => ?_).trans_eq
    (nsmul_eq_mul _ _))
  rw [Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (hG ℓ hℓ) hε

/-- The sum of the bounds for the three parts of one step. -/
private theorem step_algebra {P c P' Z y e₁ e₂ e₃ x₁ x₂ b J η η' ε N D tD tX tG : ℝ} (hP : 0 ≤ P)
    (hc : 0 ≤ c) (hP' : 0 ≤ P') (hZ : 0 ≤ Z) (hb : 0 ≤ b) (hη : 0 ≤ η) (hη' : 0 ≤ η')
    (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hND : N ≤ D)
    (hD : tD ≤ P * (c * ((1 + η * ε) * e₁) * P') * Z * e₂)
    (hX : tX ≤ P * (c * (η * ε) * P') * Z)
    (hG : tG ≤ P * (c * P') * Z * (4 * (J + η') * e₃ + η')) (hN : 0 ≤ N) (h1 : e₁ * e₂ ≤ y * b)
    (h2 : 1 ≤ x₂ * b) (h3 : e₃ ≤ 2 * x₁ * b)
    (h4 : (1 + η * ε) * y + η * ε * x₂ + D * (ε * (4 * (J + η') * (2 * x₁) + η' * x₂)) ≤ 1) :
    tD + tX + N * (ε * tG) ≤ P * c * P' * Z * b := by
  set Φ := P * (c * P') * Z with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have e1 : tD ≤ Φ * b * ((1 + η * ε) * y) := by
    refine hD.trans ?_
    calc _ = Φ * (1 + η * ε) * (e₁ * e₂) := by rw [hΦ]; ring
      _ ≤ Φ * (1 + η * ε) * (y * b) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have e2 : tX ≤ Φ * b * (η * ε * x₂) := by
    refine hX.trans ?_
    calc _ = Φ * (η * ε) * 1 := by rw [hΦ]; ring
      _ ≤ Φ * (η * ε) * (x₂ * b) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have e3 : tG ≤ Φ * b * (4 * (J + η') * (2 * x₁) + η' * x₂) := by
    refine hG.trans ?_
    have h5 : 4 * (J + η') * e₃ ≤ 4 * (J + η') * (2 * x₁ * b) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : η' * 1 ≤ η' * (x₂ * b) := mul_le_mul_of_nonneg_left h2 hη'
    calc _ ≤ Φ * (4 * (J + η') * (2 * x₁ * b) + η' * (x₂ * b)) :=
          mul_le_mul_of_nonneg_left (by linarith) hΦ0
      _ = _ := by ring
  have e4 : 0 ≤ ε * (Φ * b * (4 * (J + η') * (2 * x₁) + η' * x₂)) := by positivity
  calc tD + tX + N * (ε * tG)
      ≤ Φ * b * ((1 + η * ε) * y) + Φ * b * (η * ε * x₂) +
        D * (ε * (Φ * b * (4 * (J + η') * (2 * x₁) + η' * x₂))) := by
        refine add_le_add (add_le_add e1 e2) ?_
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 hε) hN).trans
          (mul_le_mul_of_nonneg_right hND e4)
    _ = Φ * b * ((1 + η * ε) * y + η * ε * x₂ +
          D * (ε * (4 * (J + η') * (2 * x₁) + η' * x₂))) := by ring
    _ ≤ Φ * b * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [hΦ]; ring

/-- The induction step. The projection behind the last `Plain` slot is moved through the operator on
the right side of this slot, and then the product of the heat kernel and the projection is split. -/
theorem claim_succ [Nonempty O] {M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ} {F : ModeSystem r O}
    {u : Λ₂ → r → ℝ} {p : ℕ} {E : Matrix (n × O) (n × O) ℂ} {w : Finset I}
    {J a κ T ε η η' : ℝ} {d h m : ℕ} (hb : StepBounds M F u p E w J a ε η η')
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hκ : 0 < κ) (hη : 0 ≤ η) (hη' : 0 ≤ η') (hε : 0 < ε)
    (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J) (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1)
    (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d) (hw : w.Nonempty)
    (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ) (h1 : Real.exp (ε * w.card) ≤ 2)
    (h2 : ε * κ * w.card ≤ 1 / 3) (hη1 : η * (1 + Real.exp (T * w.card)) ≤ κ / 8)
    (hη2 : d * (η' * (8 * Real.exp (4 * h * T) + Real.exp (T * w.card))) ≤ κ / 8)
    (hm : m * ε + ε ≤ T) (hC : Claim M p E w (1 - a - κ) ε m) :
    Claim M p E w (1 - a - κ) ε (m + 1) := by
  intro A₁ B ct₁ cs hAm hlen hA₁ hB v hv
  rcases List.eq_nil_or_concat' A₁ with rfl | ⟨A, S, rfl⟩
  · simp at hAm
  obtain ⟨ct, ct₂, rfl, hA, hS₁⟩ := forall₂_append_left hA₁
  obtain ⟨x, _, hS, hnil, rfl⟩ := List.forall₂_cons_left_iff.1 hS₁
  obtain rfl := List.forall₂_nil_left_iff.1 hnil
  obtain ⟨tL, tR, ht, hL, hR⟩ := hS.flip
  have hAm' : A.length = m := by simpa using hAm
  have hlen' : A.length + B.length + 1 = 2 ^ (p + 1) := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  set v' := v \ tR with hv'def
  have hv' : v' ⊆ w := Finset.sdiff_subset.trans hv
  set R' : O → Matrix n n ℂ := fun ν => S.R ν * M.D v with hR'def
  have hR' : ∀ ν, M.D v' * R' ν = R' ν := fun ν => Flips.D_mul (hR ν) (Window.D_mul_D M v)
  have hLR : ∀ ν ν', ‖S.L ν‖ * ‖R' ν'‖ ≤ x.1 := fun ν ν' => by
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hS.norm_le ν ν')
    exact (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Window.norm_D_le M v))
  have hword : word E (A ++ [S]) * (blockDiagonal fun _ => M.D v) * word E B =
      word E A * (blockDiagonal S.L * (E * blockDiagonal fun _ => M.D v') * blockDiagonal R') *
        word E B := by
    have h3 : (blockDiagonal S.R * blockDiagonal fun _ => M.D v) =
        (blockDiagonal fun _ => M.D v') * blockDiagonal R' := by
      rw [← blockDiagonal_mul, ← blockDiagonal_mul]
      exact congrArg blockDiagonal (funext fun ν => (hR' ν).symm)
    calc _ = word E A * (blockDiagonal S.L * E *
          (blockDiagonal S.R * blockDiagonal fun _ => M.D v)) * word E B := by
          rw [word_concat, Slot.op]
          simp only [mul_assoc]
      _ = _ := by
          rw [h3]
          simp only [mul_assoc]
  obtain ⟨X, hX, hsplit⟩ := hb.split v' hv'
  have hc := const_nonneg hLR
  have hP := prod_weight_nonneg (weight_of_plain (p := p) (E := E) hA)
  have hP' := prod_weight_nonneg hB
  have hz : 0 ≤ schatten p E ^ 2 ^ (p + 1) := pow_nonneg (schatten_nonneg _ _) _
  have hμ : 0 ≤ (m : ℝ) * ε := by positivity
  have hU : (1 : ℝ) ≤ w.card := by exact_mod_cast hw.card_pos
  have hU0 : (0 : ℝ) ≤ w.card := zero_le_one.trans hU
  have hτ : (0 : ℝ) ≤ ((ct.map Prod.snd).sum : ℕ) := Nat.cast_nonneg _
  have k1 : (v.card : ℝ) ≤ v'.card + tR.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have k2 : (v'.card : ℝ) ≤ (v' \ tL).card + tL.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have k3 : (tL.card : ℝ) + tR.card ≤ x.2 := by exact_mod_cast ht
  have k4 : (v.card : ℝ) ≤ w.card := by exact_mod_cast Finset.card_le_card hv
  have k5 : ∀ ℓ, (v.card : ℝ) ≤ ((v' \ M.mask ℓ) \ tL).card + x.2 + h := fun ℓ => by
    have h3 : v'.card ≤ (v' \ M.mask ℓ).card + (M.mask ℓ).card :=
      Finset.card_le_card_sdiff_add_card
    have h4 : (v' \ M.mask ℓ).card ≤ ((v' \ M.mask ℓ) \ tL).card + tL.card :=
      Finset.card_le_card_sdiff_add_card
    have h5 := hmask ℓ
    have h6 : v.card ≤ v'.card + tR.card := Finset.card_le_card_sdiff_add_card
    have h7 : v.card ≤ ((v' \ M.mask ℓ) \ tL).card + x.2 + h := by omega
    exact_mod_cast h7
  have hx₁ : 1 / 2 ≤ (1 + η * ε) *
      Real.exp (-ε * ((1 - a) * w.card - 2 * (w.card - v'.card))) :=
    scalar_half hε.le (mul_nonneg hη hε.le) ha hU0
      (by exact_mod_cast Finset.card_le_card hv') h1
  have hD := hC.diag_le hAm' hlen' hA hB hLR hL hv' hx₁ (hb.diag v' hv')
  have hRem := remainder_le hlen' hA hB hLR hX
  have hG := hC.term_le hb.field hJ hη' hε.le hV hW hmask hAm' hlen' hA hB hLR hL hv'
  have hcard : ((Finset.univ.filter fun ℓ => ¬ Disjoint (M.mask ℓ) v').card : ℝ) ≤
      d * w.card := by
    have h3 := Window.card_filter_not_disjoint_le hdeg v'
    exact_mod_cast h3.trans (Nat.mul_le_mul_left d (Finset.card_le_card hv'))
  have s1 := scalar_diag (a := a) (κ := κ) (U := w.card) hε.le hμ hτ k1 k2 (Nat.cast_nonneg _) k3
  have s2 := scalar_one (V := v.card) hε.le hμ hm hτ ha hκ.le hU0 k4 (Nat.cast_nonneg x.2)
  have s3 := fun ℓ => scalar_flip (T := T) hε.le hμ (by linarith) (Nat.cast_nonneg h) hτ ha hκ.le
    hU0 k4 (Nat.cast_nonneg x.2) (k5 ℓ) h1
  have s4 := scalar_sum hκ hU hε hκJ h2 hη hη1 hη2
  have hΦ : 0 ≤ (ct.map Prod.fst).prod * (x.1 * cs.prod) * schatten p E ^ 2 ^ (p + 1) :=
    mul_nonneg (mul_nonneg hP (mul_nonneg hc hP')) hz
  have hG' := fun ℓ => (hG ℓ).trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (s3 ℓ) (by positivity : 0 ≤ 4 * (J + η'))) le_rfl) hΦ)
  rw [hword, hsplit]
  refine (norm_trace_split_le _ _ _ _ _ _ _ _ hε.le hD hRem fun ℓ _ => hG' ℓ).trans ?_
  refine (step_algebra hP hc hP' hz (Real.exp_pos _).le hη hη' hJ hε.le (Real.exp_pos _).le
    (Real.exp_pos _).le hcard le_rfl le_rfl le_rfl (Nat.cast_nonneg _) s1 s2 le_rfl s4).trans_eq ?_
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, List.sum_append, List.sum_cons, List.sum_nil, add_zero, decay,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The claim holds for all numbers `m` of slots with `m * ε ≤ T`. -/
theorem claim_of_bounds [Nonempty O] {M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ} {F : ModeSystem r O}
    {u : Λ₂ → r → ℝ} {p : ℕ} {E : Matrix (n × O) (n × O) ℂ} {w : Finset I}
    {J a κ T ε η η' : ℝ} {d h : ℕ} (hb : StepBounds M F u p E w J a ε η η')
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hκ : 0 < κ) (hη : 0 ≤ η) (hη' : 0 ≤ η') (hε : 0 < ε)
    (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J) (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1)
    (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d) (hw : w.Nonempty)
    (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ) (h1 : Real.exp (ε * w.card) ≤ 2)
    (h2 : ε * κ * w.card ≤ 1 / 3) (hη1 : η * (1 + Real.exp (T * w.card)) ≤ κ / 8)
    (hη2 : d * (η' * (8 * Real.exp (4 * h * T) + Real.exp (T * w.card))) ≤ κ / 8) (m : ℕ)
    (hm : m * ε ≤ T) : Claim M p E w (1 - a - κ) ε m := by
  induction m with
  | zero => exact claim_zero M p E w _ ε
  | succ m ih =>
    have hm' : m * ε + ε ≤ T := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hm
      exact hm
    exact claim_succ hb hJ ha hκ hη hη' hε hV hW hmask hdeg hw hκJ h1 h2 hη1 hη2 hm'
      (ih (by linarith))

end Recursion

end SharedBath.FieldWindow
