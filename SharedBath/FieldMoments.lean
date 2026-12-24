import SharedBath.FieldMomentsExchange
import SharedBath.FieldMomentsWord
import SharedBath.Gibbs
import SharedBath.FieldWindow

/-!
# Second moments of commutators in the presence of fields

Let `H` be the Hamiltonian of a syndrome model that is coupled to fields, with the terms
`V ℓ ⊗ X ℓ`, where `X ℓ = 1` for the bounded terms and `X ℓ` is a field for the other terms. Let
`A = A₀ ⊗ 1`, where the contraction `A₀` commutes with the checks and with `H₀ + K`. Then `[H, A]`
is the sum of the operators `C ℓ = [V ℓ, A₀] ⊗ X ℓ`. The main result `withFields_second_moment_le`
bounds the expectation of `[H, A]ᴴ * [H, A]` in the Gibbs state, if `[V ℓ, A₀]` vanishes on all
syndromes outside a set `S ℓ` and if every admissible weight of `S ℓ` is at most `q`.

* The square root of the expectation of `Cᴴ * C` is a Hilbert–Schmidt norm of a multiple of `C`, so
  the terms can be treated separately (`re_trace_sum_sq_le`).
* The syndrome distribution of the Gibbs state is an admissible weight, by the window bound. This
  gives the bounded terms (`norm_trace_exp_mul_le_of_window`).
* The square of a field is expressed by commutators and by correlations of the field with one
  inserted coupling operator. The remaining field is removed at the cost of a second insertion. The
  syndrome distribution of a word with two insertions is again an admissible weight, up to the
  factor `exp (4 h T)` (`norm_trace_field_sq_le_add`).

All estimates are proved for products of `2 ^ (p + 1)` heat kernels with an error `η`, which is
arbitrarily small for large `p`. The limit `η → 0` is taken in `norm_trace_field_sq_le`.
-/

noncomputable section

namespace SharedBath.FieldMoments

open scoped Matrix Kronecker symmDiff Matrix.Norms.L2Operator Topology
open Window Filter

/-- An estimate with an error that depends continuously on `η > 0` also holds for `η = 0`. -/
theorem le_of_forall_pos_le {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (h : ∀ η, 0 < η → x ≤ f η) :
    x ≤ f 0 :=
  ge_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun η hη => h η hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), x ≤ f η)

/-! ## The window bound -/

section window

variable {n I Λ Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ] [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

theorem heat_pow (M : SyndromeModel n I Λ Γ) (β : ℝ) (p : ℕ) :
    heat M β p ^ 2 ^ (p + 1) = NormedSpace.exp (-(β : ℂ) • M.H) := by
  rw [heat, ← Matrix.exp_nsmul, nsmul_div]

theorem weight_nonneg_of_admissible {syn : Γ → Finset I} {T θ q : ℝ} {A : Finset (Finset I)}
    (hq : ∀ μ, Admissible syn T θ μ → ∑ s ∈ A, μ s ≤ q) : 0 ≤ q := by
  have h := hq (fun _ => 0) ⟨fun _ => le_rfl, fun _ h => absurd rfl h, by simp, fun g q _ => by
    simp only [Finset.sum_const_zero]
    exact (Real.exp_pos _).le⟩
  simpa using h

/-- If `p` is large, then the window bound for words holds for all Pauli operators `g` at once. The
bound depends on `g` only through the syndrome, and there are finitely many syndromes. -/
theorem eventually_wordWindow [Nonempty n] [Nonempty O] (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {J a κ T β : ℝ} {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a)
    (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β) (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J)
    (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1) (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J)
    (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d)
    (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ)
    (hcomp : ∀ g, partition (scale (M.withFields F u) (M.sgn g)) β ≤
      Real.exp (a * β * (M.syn g).card) * partition (M.withFields F u) β) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, WordWindow M (heat (M.withFields F u) β p) p
      (partition (M.withFields F u) β) T (1 - a - κ) η := by
  have key : ∀ s : Finset I, ∀ᶠ p : ℕ in atTop, ∀ g, M.syn g = s →
      ∀ (v : List (Slot n O)) (ct : List (ℝ × ℕ)), v.length = 2 ^ (p + 1) →
        List.Forall₂ (fun S x => S.Plain M x.1 x.2) v ct → ∀ q, q ⊆ M.syn g →
          ‖(word (heat (M.withFields F u) β p) v *
            (M.D (M.syn g \ q) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ ≤
            (1 + η) * ((ct.map Prod.fst).prod * partition (M.withFields F u) β *
              Real.exp (-T * ((1 - a - κ) * (M.syn g).card - 2 * q.card) +
                2 * T * (ct.map Prod.snd).sum)) := by
    intro s
    by_cases hs : ∃ g, M.syn g = s
    · obtain ⟨g, rfl⟩ := hs
      filter_upwards [norm_trace_word_window_le M F u hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ g
        (hcomp g) hη] with p hp g' hg'
      rw [hg']
      exact hp
    · exact Eventually.of_forall fun p g hg => absurd ⟨g, hg⟩ hs
  filter_upwards [eventually_all.2 key] with p hp g
  exact hp _ g rfl

/-- The expectation in the Gibbs state of an operator `Y` that commutes with the checks and vanishes
on all syndromes outside `A` is small if every admissible weight of `A` is small. -/
theorem norm_trace_exp_mul_le_of_window [Nonempty n] [Nonempty O] {M : SyndromeModel n I Λ Γ}
    {M' : SyndromeModel (n × O) I Λ Γ} {β T θ : ℝ} (hT : 0 < T)
    (hwin : ∀ η, 0 < η →
      ∀ᶠ p : ℕ in atTop, WordWindow M (heat M' β p) p (partition M' β) T θ η)
    {A : Finset (Finset I)} {q y : ℝ} (hy : 0 ≤ y)
    (hq : ∀ μ, Admissible M.syn T θ μ → ∑ s ∈ A, μ s ≤ q) {Y : O → Matrix n n ℂ}
    (hY : ∀ ν, ‖Y ν‖ ≤ y) (hYP : ∀ ν s, Y ν * M.P s = M.P s * Y ν)
    (hYA : ∀ ν s, s ∉ A → Y ν * M.P s = 0) :
    ‖(NormedSpace.exp (-(β : ℂ) • M'.H) * Matrix.blockDiagonal Y).trace‖ ≤
      y * partition M' β * q := by
  have h1 : ∀ η, 0 < η → ‖(NormedSpace.exp (-(β : ℂ) • M'.H) * Matrix.blockDiagonal Y).trace‖ ≤
      (1 + η) * (y * partition M' β) * q := by
    intro η hη
    obtain ⟨p, hp⟩ := (hwin η hη).exists
    have h2 := norm_trace_word_mul_le_of_window hp (schatten_heat_pow M' β p)
      (partition_pos M' β) hT hη hy hq List.length_replicate (forall₂_plain_trivial _) hY hYP hYA
    rw [word_trivial, heat_pow] at h2
    simpa using h2
  have h2 := le_of_forall_pos_le (f := fun η => (1 + η) * (y * partition M' β) * q)
    (by fun_prop) h1
  simpa using h2

end window

/-! ## The field terms -/

section field

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- The second moment of a field term, with an error `η > 0`. In the second summand,
`(1 + η) * (4 * exp (2 T * 2 h) * Z) * q` is the bound for a word with two insertions, and
`2 * (J + η) * … + η * (4 * Z)` is the resulting bound for a word with one insertion and a field. -/
theorem norm_trace_field_sq_le_add [Nonempty n] [Nonempty O] (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {J T β θ : ℝ} {h : ℕ} (hJ : 0 ≤ J) (hT : 0 < T)
    (hβ : 0 < β) (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1)
    (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hwin : ∀ η, 0 < η → ∀ᶠ p : ℕ in atTop, WordWindow M (heat (M.withFields F u) β p) p
      (partition (M.withFields F u) β) T θ η) (j : Λ₂) {A : Finset (Finset I)} {q M₂ : ℝ}
    (hq : ∀ μ, Admissible M.syn T θ μ → ∑ s ∈ A, μ s ≤ q) (huM : ∑ s, u j s ^ 2 ≤ M₂)
    {B : Matrix n n ℂ} (hB : ‖B‖ ≤ 4) (hBP : ∀ s, B * M.P s = M.P s * B)
    (hBA : ∀ s, s ∉ A → B * M.P s = 0) {η : ℝ} (hη : 0 < η) :
    ‖(NormedSpace.exp (-(β : ℂ) • (M.withFields F u).H) *
        (B ⊗ₖ (F.field (u j) * F.field (u j)))).trace‖ ≤
      4 * partition (M.withFields F u) β * q * (M₂ + 2 * J / β) +
        2 * (2 * (J + η) * ((1 + η) * (4 * Real.exp (2 * T * (2 * h)) *
          partition (M.withFields F u) β) * q) + η * (4 * partition (M.withFields F u) β)) *
          (J + η * ∑ s, |u j s| * ∑ j', |u j' s|) +
        2 * η * (‖B ⊗ₖ F.field (u j)‖ * partition (M.withFields F u) β) *
          ∑ s, |u j s| / (1 - Real.exp (-(β * F.ω s))) := by
  have hq0 : 0 ≤ q := weight_nonneg_of_admissible hq
  have hZ0 : 0 < partition (M.withFields F u) β := partition_pos _ β
  obtain ⟨p, h1, h2, h3, h4⟩ := ((norm_trace_lower_mul_word_sub_le M F u hβ hη).and
    ((norm_trace_word_mul_raise_sub_le M F u hβ hη).and
      ((norm_trace_field_mul_word_le M F u hβ hη).and (hwin η hη)))).exists
  have hZ := schatten_heat_pow (M.withFields F u) β p
  have hk : ∀ s, ‖(NormedSpace.exp (-(β : ℂ) • (M.withFields F u).H) *
      (B ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ))).trace‖ ≤
        4 * partition (M.withFields F u) β * q := fun s => by
    rw [Matrix.kronecker_diagonal]
    refine norm_trace_exp_mul_le_of_window hT hwin (by norm_num) hq (fun ν => ?_) (fun ν t => ?_)
      fun ν t ht => ?_
    · rw [op_smul_eq_smul]
      refine (norm_smul_le_of_le_one ?_ B).trans hB
      rw [Complex.norm_real]
      exact F.abs_comm_le s ν
    · rw [op_smul_eq_smul, smul_mul_assoc, hBP, mul_smul_comm]
    · rw [op_smul_eq_smul, smul_mul_assoc, hBA t ht, smul_zero]
  set Z := partition (M.withFields F u) β with hZdef
  set E := heat (M.withFields F u) β p with hE
  set v₀ := List.replicate (2 ^ (p + 1)) (trivialSlot n O) with hv₀
  have hlen : v₀.length = 2 ^ (p + 1) := List.length_replicate
  have hplain : List.Forall₂ (fun S t => S.Plain M 1 t) v₀ (List.replicate (2 ^ (p + 1)) 0) :=
    forall₂_plain_trivial _
  have hword : word E v₀ = NormedSpace.exp (-(β : ℂ) • (M.withFields F u).H) := by
    rw [hv₀, word_trivial, hE, heat_pow]
  have hrel : ∀ φ : O → O, (v₀.map fun S => S.relabel φ φ) = v₀ := fun φ => by
    rw [hv₀, List.map_replicate]
    rfl
  -- A word with two insertions flips at most `2 h` checks, so the window bound applies to it.
  set B₂ := (1 + η) * (4 * Real.exp (2 * T * (2 * h)) * Z) * q with hB₂
  have hB₂0 : 0 ≤ B₂ := by positivity
  have htwo : ∀ j' v' j'' v'', Inserted (M.V (.inr j')) v₀ v' → Inserted (M.V (.inr j'')) v' v'' →
      ‖(word E v'' * Matrix.blockDiagonal fun _ => B).trace‖ ≤ B₂ := by
    intro j' v' j'' v'' hi hi'
    obtain ⟨ts', h5, h6⟩ := exists_plain_of_inserted hplain (hW j') (hmask _) (M.V_mul_P _) hi
    obtain ⟨ts'', h7, h8⟩ := exists_plain_of_inserted h5 (hW j'') (hmask _) (M.V_mul_P _) hi'
    have h9 := norm_trace_word_mul_le_of_window h4 hZ hZ0 hT hη (by norm_num : (0 : ℝ) ≤ 4) hq
      (((length_of_inserted hi').trans (length_of_inserted hi)).trans hlen) h7
      (Y := fun _ => B) (fun _ => hB) (fun _ => hBP) (fun _ => hBA)
    have h10 : (ts''.sum : ℝ) = 2 * h := by
      rw [h8, h6]
      simp only [List.sum_replicate, smul_zero, zero_add]
      push_cast
      ring
    rwa [h10] at h9
  -- The field next to a word with one insertion is exchanged for a second insertion.
  set B₁ := 2 * (J + η) * B₂ + η * (4 * Z) with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hone : ∀ j' v', Inserted (M.V (.inr j')) v₀ v' →
      ‖(word E v' * (B ⊗ₖ F.field (u j))).trace‖ ≤ B₁ := by
    intro j' v' hi
    obtain ⟨ts', h5, -⟩ := exists_plain_of_inserted hplain (hW j') (hmask _) (M.V_mul_P _) hi
    have h7 := h3 v' _ ((length_of_inserted hi).trans hlen) (forall₂_weight p E h5) (fun _ => B) 4
      (fun _ => hB) j B₂ fun j'' v'' _ hi' => htwo j' v' j'' v'' hi hi'
    have h8 : (word E v' * (B ⊗ₖ F.field (u j))).trace =
        (((1 : Matrix n n ℂ) ⊗ₖ F.field (u j)) * word E v' *
          Matrix.blockDiagonal fun _ => B).trace := by
      rw [← Matrix.kronecker_one, mul_assoc,
        Matrix.trace_mul_comm ((1 : Matrix n n ℂ) ⊗ₖ F.field (u j)), mul_assoc,
        ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    rw [h8]
    refine h7.trans ?_
    rw [List.prod_replicate, one_pow, one_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hB₂0) le_rfl
    exact mul_le_mul_of_nonneg_left (add_le_add (hu j) le_rfl) two_pos.le
  -- Moving `b s` and `(b s)†` through the word costs at most `(1 - exp (-β ω s)) * R s`, where `R`
  -- is the function in `norm_trace_mul_kronecker_field_sq_le`.
  have hweight := forall₂_weight p E hplain
  have hR : ∀ s, (1 - Real.exp (-(β * F.ω s))) * (1 / F.ω s + η) * (∑ j', |u j' s|) * B₁ +
      η * (‖B ⊗ₖ F.field (u j)‖ * Z) = (1 - Real.exp (-(β * F.ω s))) *
        ((1 / F.ω s + η) * (∑ j', |u j' s|) * B₁ +
          η * (‖B ⊗ₖ F.field (u j)‖ * Z) / (1 - Real.exp (-(β * F.ω s)))) := fun s => by
    have h6 := mul_div_cancel₀ (η * (‖B ⊗ₖ F.field (u j)‖ * Z))
      (one_sub_exp_neg_pos (mul_pos hβ (F.ω_pos s))).ne'
    linear_combination -h6
  refine (norm_trace_mul_kronecker_field_sq_le F (u j) B _ hβ (fun s =>
    (1 / F.ω s + η) * (∑ j', |u j' s|) * B₁ +
      η * (‖B ⊗ₖ F.field (u j)‖ * Z) / (1 - Real.exp (-(β * F.ω s)))) hk (fun s => ?_)
        fun s => ?_).trans ?_
  · have h6 := h1 s v₀ _ hlen hweight (B ⊗ₖ F.field (u j)) B₁ hone
    rw [hrel, hword, List.prod_replicate, one_pow, one_mul] at h6
    exact h6.trans_eq (hR s)
  · have h6 := h2 s v₀ _ hlen hweight (B ⊗ₖ F.field (u j)) B₁ hone
    rw [hrel, hword, List.prod_replicate, one_pow, one_mul] at h6
    exact h6.trans_eq (hR s)
  · exact sum_modes_le F.ω_pos u j hβ (by positivity) hB₁0 (hu j) huM

/-- The second moment of a field term. Let `B` commute with the checks and vanish on all syndromes
outside `A`. If every admissible weight of `A` is at most `q`, then the expectation of the product
of `B` and the square of the field `j` in the Gibbs state is at most a constant times `q`. -/
theorem norm_trace_field_sq_le [Nonempty n] [Nonempty O] (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {J T β θ : ℝ} {h : ℕ} (hJ : 0 ≤ J) (hT : 0 < T)
    (hβ : 0 < β) (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1)
    (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hwin : ∀ η, 0 < η → ∀ᶠ p : ℕ in atTop, WordWindow M (heat (M.withFields F u) β p) p
      (partition (M.withFields F u) β) T θ η) (j : Λ₂) {A : Finset (Finset I)} {q M₂ : ℝ}
    (hq : ∀ μ, Admissible M.syn T θ μ → ∑ s ∈ A, μ s ≤ q) (huM : ∑ s, u j s ^ 2 ≤ M₂)
    {B : Matrix n n ℂ} (hB : ‖B‖ ≤ 4) (hBP : ∀ s, B * M.P s = M.P s * B)
    (hBA : ∀ s, s ∉ A → B * M.P s = 0) :
    ‖(NormedSpace.exp (-(β : ℂ) • (M.withFields F u).H) *
        (B ⊗ₖ (F.field (u j) * F.field (u j)))).trace‖ ≤
      (4 * (M₂ + 2 * J / β) + 16 * J ^ 2 * Real.exp (4 * h * T)) * q *
        partition (M.withFields F u) β := by
  have h1 := le_of_forall_pos_le (by fun_prop) fun η hη =>
    norm_trace_field_sq_le_add M F u hJ hT hβ hW hu hmask hwin j hq huM hB hBP hBA (η := η) hη
  refine h1.trans_eq ?_
  have h2 : 2 * T * (2 * h) = 4 * h * T := by ring
  rw [h2]
  ring

end field

/-! ## Reduction to the single terms -/

section reduction

open scoped ComplexOrder

/-- The expectation of an operator in the Gibbs state at a finite inverse temperature. -/
theorem re_trace_gibbs_mul {m : Type} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ} {β : ℝ}
    (hH : (-(β : ℂ) • H).IsHermitian) (hβ : 0 ≤ β) (X : Matrix m m ℂ) :
    (gibbs H (ENNReal.ofReal β) * X).trace.re = (NormedSpace.exp (-(β : ℂ) • H) * X).trace.re /
      (NormedSpace.exp (-(β : ℂ) • H)).trace.re := by
  have h1 : (NormedSpace.exp (-(β : ℂ) • H)).trace =
      ((NormedSpace.exp (-(β : ℂ) • H)).trace.re : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hH.exp.eq]
  rw [gibbs, gibbsWeight, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ,
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]

open HilbertSchmidt in
/-- If the second moment of each operator `C ℓ` in the state `ρ` is at most `K`, then the second
moment of the sum is at most `(|Λ| √K) ^ 2`. -/
theorem re_trace_sum_sq_le {m Λ : Type} [Fintype m] [DecidableEq m] [Fintype Λ]
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) {C : Λ → Matrix m m ℂ} {K : ℝ}
    (hC : ∀ ℓ, (ρ * ((C ℓ)ᴴ * C ℓ)).trace.re ≤ K) :
    (ρ * ((∑ ℓ, C ℓ)ᴴ * ∑ ℓ, C ℓ)).trace.re ≤ (Fintype.card Λ * √K) ^ 2 := by
  obtain ⟨B, hB, hBB, -⟩ := exists_sqrt hρ
  rw [trace_mul_conjTranspose_mul_self hB hBB]
  refine pow_le_pow_left₀ (hs_nonneg _) ?_ 2
  rw [Matrix.sum_mul]
  refine (hs_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (√K) fun ℓ _ => ?_).trans (by simp)
  refine Real.le_sqrt_of_sq_le ?_
  rw [← trace_mul_conjTranspose_mul_self hB hBB]
  exact hC ℓ

variable {n I Λ Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- An operator on `ℂ^n` that commutes with `H₀ + K` also commutes with the energy of the modes. Its
commutator with the Hamiltonian is the sum of the commutators with the terms `V ℓ`. -/
theorem commutator_withFields (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O)
    (u : Λ₂ → r → ℝ) {A₀ : Matrix n n ℂ} (hAH : (M.H0 + M.K) * A₀ = A₀ * (M.H0 + M.K)) :
    (M.withFields F u).H * (A₀ ⊗ₖ (1 : Matrix O O ℂ)) -
        (A₀ ⊗ₖ (1 : Matrix O O ℂ)) * (M.withFields F u).H =
      ∑ ℓ, ((M.withFields F u).V ℓ * (A₀ ⊗ₖ (1 : Matrix O O ℂ)) -
        (A₀ ⊗ₖ (1 : Matrix O O ℂ)) * (M.withFields F u).V ℓ) := by
  have h1 : (M.withFields F u).H0 = M.H0 ⊗ₖ (1 : Matrix O O ℂ) := by
    ext ⟨x, ν⟩ ⟨y, ν'⟩
    simp only [SyndromeModel.H0, SyndromeModel.withFields, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Finset.sum_mul, smul_eq_mul, mul_assoc]
  have h2 : ((M.withFields F u).H0 + (M.withFields F u).K) * (A₀ ⊗ₖ (1 : Matrix O O ℂ)) =
      (A₀ ⊗ₖ (1 : Matrix O O ℂ)) * ((M.withFields F u).H0 + (M.withFields F u).K) := by
    have h3 : (M.withFields F u).H0 + (M.withFields F u).K = (M.H0 + M.K) ⊗ₖ (1 : Matrix O O ℂ) +
        (1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal fun ν => (F.energy ν : ℂ) := by
      rw [h1, Matrix.add_kronecker, add_assoc]
      rfl
    rw [h3, add_mul, mul_add]
    simp only [← Matrix.mul_kronecker_mul, hAH, one_mul, mul_one]
  rw [SyndromeModel.H, add_mul, mul_add, h2, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]
  abel

omit [DecidableEq n] in
/-- The commutator of `V ⊗ X` with an operator on `ℂ^n`, multiplied by its adjoint. -/
theorem commutator_kronecker_sq {V A₀ : Matrix n n ℂ} {X : Matrix O O ℂ} (hX : X.IsHermitian) :
    ((V ⊗ₖ X) * (A₀ ⊗ₖ (1 : Matrix O O ℂ)) - (A₀ ⊗ₖ (1 : Matrix O O ℂ)) * (V ⊗ₖ X))ᴴ *
        ((V ⊗ₖ X) * (A₀ ⊗ₖ (1 : Matrix O O ℂ)) - (A₀ ⊗ₖ (1 : Matrix O O ℂ)) * (V ⊗ₖ X)) =
      ((V * A₀ - A₀ * V)ᴴ * (V * A₀ - A₀ * V)) ⊗ₖ (X * X) := by
  have h1 : (V ⊗ₖ X) * (A₀ ⊗ₖ (1 : Matrix O O ℂ)) - (A₀ ⊗ₖ (1 : Matrix O O ℂ)) * (V ⊗ₖ X) =
      (V * A₀ - A₀ * V) ⊗ₖ X := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    ext ⟨x, ν⟩ ⟨y, ν'⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, sub_mul]
  rw [h1, Matrix.conjTranspose_kronecker, hX.eq, ← Matrix.mul_kronecker_mul]

variable (M : SyndromeModel n I Λ Γ) {A₀ : Matrix n n ℂ} (ℓ : Λ)

/-- If `A₀` commutes with the checks and `C = [V ℓ, A₀]`, then `Cᴴ * C` commutes with the checks. -/
theorem commutator_sq_mul_P (hAP : ∀ s, A₀ * M.P s = M.P s * A₀) (s : Finset I) :
    (M.V ℓ * A₀ - A₀ * M.V ℓ)ᴴ * (M.V ℓ * A₀ - A₀ * M.V ℓ) * M.P s =
      M.P s * ((M.V ℓ * A₀ - A₀ * M.V ℓ)ᴴ * (M.V ℓ * A₀ - A₀ * M.V ℓ)) := by
  have h1 : (M.V ℓ * A₀ - A₀ * M.V ℓ) * M.P s =
      M.P (s ∆ M.mask ℓ) * (M.V ℓ * A₀ - A₀ * M.V ℓ) := by
    rw [sub_mul, mul_sub]
    congr 1
    · rw [mul_assoc, hAP, ← mul_assoc, M.V_mul_P, mul_assoc]
    · rw [mul_assoc, M.V_mul_P, ← mul_assoc, hAP, mul_assoc]
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (M.P_hermitian _).eq,
    (M.P_hermitian _).eq] at h2
  rw [mul_assoc, h1, ← mul_assoc, ← h2, mul_assoc]

/-- If `A₀` is a contraction, `‖V ℓ‖ ≤ J` and `C = [V ℓ, A₀]`, then `‖Cᴴ * C‖ ≤ 4 * J ^ 2`. -/
theorem norm_commutator_sq_le (hA1 : ‖A₀‖ ≤ 1) {J : ℝ} (hJ : ‖M.V ℓ‖ ≤ J) :
    ‖(M.V ℓ * A₀ - A₀ * M.V ℓ)ᴴ * (M.V ℓ * A₀ - A₀ * M.V ℓ)‖ ≤ 4 * J ^ 2 := by
  have h1 : ‖M.V ℓ * A₀ - A₀ * M.V ℓ‖ ≤ 2 * J := by
    have h2 : ‖M.V ℓ * A₀‖ ≤ J := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hA1).trans hJ)
    have h3 : ‖A₀ * M.V ℓ‖ ≤ J := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hA1).trans hJ)
    exact (norm_sub_le _ _).trans (by linarith)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  refine (mul_le_mul h1 h1 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq ?_
  ring

end reduction

end SharedBath.FieldMoments

namespace SharedBath

open scoped Matrix Kronecker symmDiff Matrix.Norms.L2Operator
open FieldMoments

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- The second moment of the commutator of the Hamiltonian with an operator that commutes with the
memory and with most local terms. -/
theorem withFields_second_moment_le [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {J a κ T β : ℝ} {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a)
    (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β) (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J)
    (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1) (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J)
    (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d)
    (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ)
    (hcomp : ∀ g, Window.partition (Window.scale (M.withFields F u) (M.sgn g)) β ≤
      Real.exp (a * β * (M.syn g).card) * Window.partition (M.withFields F u) β)
    {A₀ : Matrix n n ℂ} (hA1 : ‖A₀‖ ≤ 1) (hAH : (M.H0 + M.K) * A₀ = A₀ * (M.H0 + M.K))
    (hAP : ∀ s, A₀ * M.P s = M.P s * A₀) (S : Λ₁ ⊕ Λ₂ → Finset (Finset I))
    (hS : ∀ ℓ s, s ∉ S ℓ → (M.V ℓ * A₀ - A₀ * M.V ℓ) * M.P s = 0) {q M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hq : ∀ μ, Admissible M.syn T (1 - a - κ) μ → ∀ ℓ, ∑ s ∈ S ℓ, μ s ≤ q)
    (huM : ∀ j, ∑ s, u j s ^ 2 ≤ M₂) :
    let H := (M.withFields F u).H
    let A := A₀ ⊗ₖ (1 : Matrix O O ℂ)
    (Matrix.trace (gibbs H (ENNReal.ofReal β) * ((H * A - A * H)ᴴ * (H * A - A * H)))).re ≤
      (Fintype.card (Λ₁ ⊕ Λ₂) * Real.sqrt ((4 * J ^ 2 + 4 * (M₂ + 2 * J / β) +
        16 * J ^ 2 * Real.exp (4 * h * T)) * q)) ^ 2 := by
  dsimp only
  have hβ : 0 < β := hT.trans_le hTβ
  have hZ0 : 0 < Window.partition (M.withFields F u) β := Window.partition_pos _ β
  have hwin := fun η (hη : 0 < η) =>
    eventually_wordWindow M F u hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ hcomp hη
  rw [commutator_withFields M F u hAH]
  refine re_trace_sum_sq_le (gibbs_posSemidef (Window.H_isHermitian _) _) fun ℓ => ?_
  have hq0 : 0 ≤ q := weight_nonneg_of_admissible fun μ hμ => hq μ hμ ℓ
  have hzero : ∀ s, s ∉ S ℓ → (M.V ℓ * A₀ - A₀ * M.V ℓ)ᴴ * (M.V ℓ * A₀ - A₀ * M.V ℓ) * M.P s = 0 :=
    fun s hs => by rw [mul_assoc, hS ℓ s hs, mul_zero]
  rw [re_trace_gibbs_mul (Window.isHermitian_neg_smul_H (M.withFields F u) β) hβ.le]
  refine (div_le_iff₀ hZ0).2 ((Complex.re_le_norm _).trans ?_)
  have h1 : 0 ≤ 4 * J ^ 2 := by positivity
  have h2 : 0 ≤ 4 * (M₂ + 2 * J / β) := by positivity
  have h3 : 0 ≤ 16 * J ^ 2 * Real.exp (4 * h * T) := by positivity
  rcases ℓ with ℓ | j
  · have h4 := norm_trace_exp_mul_le_of_window (β := β) (M := M) (M' := M.withFields F u) hT hwin h1
      (fun μ hμ => hq μ hμ (.inl ℓ))
      (Y := fun _ => (M.V (.inl ℓ) * A₀ - A₀ * M.V (.inl ℓ))ᴴ *
        (M.V (.inl ℓ) * A₀ - A₀ * M.V (.inl ℓ)))
      (fun _ => norm_commutator_sq_le M (.inl ℓ) hA1 (hV ℓ))
      (fun _ => commutator_sq_mul_P M (.inl ℓ) hAP) fun _ => hzero
    have h5 : (M.withFields F u).V (.inl ℓ) = M.V (.inl ℓ) ⊗ₖ (1 : Matrix O O ℂ) := rfl
    rw [h5, commutator_kronecker_sq Matrix.isHermitian_one, mul_one, Matrix.kronecker_one]
    refine h4.trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hq0) hZ0.le
    linarith
  · have h4 := norm_trace_field_sq_le M F u hJ hT hβ hW hu hmask hwin j
      (fun μ hμ => hq μ hμ (.inr j)) (huM j)
      ((norm_commutator_sq_le M (.inr j) hA1 (hW j)).trans_eq (by norm_num))
      (commutator_sq_mul_P M (.inr j) hAP) hzero
    have h5 : (M.withFields F u).V (.inr j) = M.V (.inr j) ⊗ₖ F.field (u j) := rfl
    rw [h5, commutator_kronecker_sq (F.field_isHermitian (u j))]
    refine h4.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hq0) hZ0.le
    linarith

end SharedBath
