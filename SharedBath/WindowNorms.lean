import SharedBath.Syndrome
import Mathlib.Analysis.Matrix.PosDef

/-!
# Schatten norms at powers of two

For `N = 2 ^ (p + 1)` we use the norm `schatten p Y = (Tr (Yᴴ * Y) ^ (2 ^ p)) ^ (1 / N)` on complex
matrices. It is defined by recursion on `p`, which avoids real powers: the square of the norm with
exponent `2 * N` of `Y` is the norm with exponent `N` of `Yᴴ * Y`.

The main results are

* `norm_trace_prod_le`: Hölder's inequality for the trace of a word of length `N`,
* `schatten_mul_le_left` and `schatten_mul_le_right`: a factor can be estimated in operator norm,
* `schatten_exp_pow`: the norm of the exponential of a self-adjoint matrix.
-/

noncomputable section

namespace SharedBath.Window

open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n]

/-- The Schatten norm with exponent `2 ^ (p + 1)`. -/
def schatten : ℕ → Matrix n n ℂ → ℝ
  | 0, Y => √(Yᴴ * Y).trace.re
  | p + 1, Y => √(schatten p (Yᴴ * Y))

theorem schatten_nonneg (p : ℕ) (Y : Matrix n n ℂ) : 0 ≤ schatten p Y := by
  cases p <;> exact Real.sqrt_nonneg _

theorem schatten_succ_sq (p : ℕ) (Y : Matrix n n ℂ) :
    schatten (p + 1) Y ^ 2 = schatten p (Yᴴ * Y) :=
  Real.sq_sqrt (schatten_nonneg _ _)

theorem trace_conjTranspose_mul_self_re (Y : Matrix n n ℂ) :
    (Yᴴ * Y).trace.re = ∑ j, ∑ i, ‖Y i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem trace_conjTranspose_mul_self_re_nonneg (Y : Matrix n n ℂ) : 0 ≤ (Yᴴ * Y).trace.re := by
  rw [trace_conjTranspose_mul_self_re]
  positivity

/-- The Cauchy–Schwarz inequality for the trace. -/
theorem norm_trace_mul_le (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ schatten 0 A * schatten 0 B := by
  have h1 : ‖(A * B).trace‖ ≤ ∑ x : n × n, ‖A x.2 x.1‖ * ‖B x.1 x.2‖ := by
    rw [Matrix.trace_mul_comm, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
    exact Finset.sum_le_sum fun j _ => by rw [norm_mul, mul_comm]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
  rw [schatten, schatten, trace_conjTranspose_mul_self_re, trace_conjTranspose_mul_self_re,
    Fintype.sum_prod_type, Fintype.sum_prod_type_right]

theorem prod_schatten_nonneg (p : ℕ) (L : List (Matrix n n ℂ)) :
    0 ≤ (L.map (schatten p)).prod :=
  List.prod_nonneg fun x hx => by
    obtain ⟨Y, -, rfl⟩ := List.mem_map.1 hx
    exact schatten_nonneg _ _

variable [DecidableEq n]

/-- The trace of a power of a product does not depend on the order of the factors. -/
theorem trace_mul_pow_comm (A B : Matrix n n ℂ) (k : ℕ) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k => rw [pow_succ, ← mul_assoc, mul_pow_mul, mul_assoc, Matrix.trace_mul_comm,
      mul_assoc, ← pow_succ]

/-- The power of the norm that is a trace. -/
theorem schatten_pow (p : ℕ) (Y : Matrix n n ℂ) :
    schatten p Y ^ 2 ^ (p + 1) = ((Yᴴ * Y) ^ 2 ^ p).trace.re := by
  induction p generalizing Y with
  | zero =>
    simp only [zero_add, pow_one, pow_zero]
    exact Real.sq_sqrt (trace_conjTranspose_mul_self_re_nonneg Y)
  | succ p ih =>
    rw [pow_succ' 2 (p + 1), pow_mul, schatten_succ_sq, ih, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← sq, ← pow_mul, ← pow_succ']

theorem schatten_conjTranspose (p : ℕ) (Y : Matrix n n ℂ) : schatten p Yᴴ = schatten p Y := by
  refine (pow_left_inj₀ (schatten_nonneg _ _) (schatten_nonneg _ _)
    (pow_ne_zero (p + 1) two_ne_zero)).1 ?_
  rw [schatten_pow, schatten_pow, Matrix.conjTranspose_conjTranspose, trace_mul_pow_comm]

/-- If Hölder's inequality holds at the exponent `N`, then the norm of a product at `N` is at most
the product of the norms at `2 * N`. -/
theorem schatten_mul_le_of_holder {p : ℕ}
    (hp : ∀ L : List (Matrix n n ℂ), L.length = 2 ^ (p + 1) →
      ‖L.prod.trace‖ ≤ (L.map (schatten p)).prod) (A B : Matrix n n ℂ) :
    schatten p (A * B) ≤ schatten (p + 1) A * schatten (p + 1) B := by
  refine le_of_pow_le_pow_left₀ (pow_ne_zero (p + 1) two_ne_zero)
    (mul_nonneg (schatten_nonneg _ _) (schatten_nonneg _ _)) ?_
  have h := hp (List.replicate (2 ^ p) [Aᴴ * A, B * Bᴴ]).flatten (by simp [pow_succ])
  have e1 : ((A * B)ᴴ * (A * B)) = Bᴴ * (Aᴴ * A * B) := by
    simp only [Matrix.conjTranspose_mul, mul_assoc]
  have e2 : schatten p (B * Bᴴ) = schatten (p + 1) B ^ 2 := by
    rw [← schatten_conjTranspose (p + 1) B, schatten_succ_sq, Matrix.conjTranspose_conjTranspose]
  rw [schatten_pow, e1, trace_mul_pow_comm]
  calc ((Aᴴ * A * B * Bᴴ) ^ 2 ^ p).trace.re ≤ ‖((Aᴴ * A * B * Bᴴ) ^ 2 ^ p).trace‖ :=
        Complex.re_le_norm _
    _ ≤ (schatten p (Aᴴ * A) * schatten p (B * Bᴴ)) ^ 2 ^ p := by
        simpa [List.prod_flatten, List.map_flatten, mul_assoc] using h
    _ = _ := by rw [← schatten_succ_sq, e2, ← mul_pow, ← pow_mul, ← pow_succ']

/-- A word of even length can be rewritten as a word in products of neighbours. -/
theorem exists_pairs {p : ℕ}
    (hp : ∀ A B : Matrix n n ℂ, schatten p (A * B) ≤ schatten (p + 1) A * schatten (p + 1) B)
    (k : ℕ) : ∀ L : List (Matrix n n ℂ), L.length = 2 * k → ∃ L' : List (Matrix n n ℂ),
      L'.length = k ∧ L'.prod = L.prod ∧
        (L'.map (schatten p)).prod ≤ (L.map (schatten (p + 1))).prod := by
  induction k with
  | zero =>
    intro L hL
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hL)
    exact ⟨[], rfl, rfl, by simp⟩
  | succ k ih =>
    intro L hL
    match L, hL with
    | A :: B :: L, hL =>
      obtain ⟨L', h1, h2, h3⟩ := ih L (by simp only [List.length_cons] at hL; omega)
      refine ⟨(A * B) :: L', by simp [h1], by simp [h2, mul_assoc], ?_⟩
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      refine mul_le_mul (hp A B) h3 ?_ (mul_nonneg (schatten_nonneg _ _) (schatten_nonneg _ _))
      exact prod_schatten_nonneg p L'

/-- Hölder's inequality for the trace of a word whose length is the exponent of the norm. -/
theorem norm_trace_prod_le (p : ℕ) : ∀ L : List (Matrix n n ℂ), L.length = 2 ^ (p + 1) →
    ‖L.prod.trace‖ ≤ (L.map (schatten p)).prod := by
  induction p with
  | zero =>
    intro L hL
    obtain ⟨A, B, rfl⟩ := List.length_eq_two.1 (by simpa using hL)
    simpa using norm_trace_mul_le A B
  | succ p ih =>
    intro L hL
    obtain ⟨L', h1, h2, h3⟩ := exists_pairs (schatten_mul_le_of_holder ih) (2 ^ (p + 1)) L
      (by rw [hL, pow_succ' 2 (p + 1)])
    rw [← h2]
    exact (ih L' h1).trans h3

/-- The trace of a power is bounded by the power of the norm. -/
theorem re_trace_pow_le (p : ℕ) (X : Matrix n n ℂ) :
    (X ^ 2 ^ (p + 1)).trace.re ≤ schatten p X ^ 2 ^ (p + 1) := by
  refine (Complex.re_le_norm _).trans ?_
  simpa using norm_trace_prod_le p (List.replicate (2 ^ (p + 1)) X) (by simp)

theorem schatten_zero_mul_le (C Y : Matrix n n ℂ) :
    schatten 0 (C * Y) ≤ ‖C‖ * schatten 0 Y := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (norm_nonneg _) (schatten_nonneg _ _), ?_⟩
  rw [mul_pow, schatten, Real.sq_sqrt (trace_conjTranspose_mul_self_re_nonneg Y),
    trace_conjTranspose_mul_self_re, trace_conjTranspose_mul_self_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := Matrix.l2_opNorm_mulVec C (WithLp.toLp 2 fun i => Y i j)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h'
  exact h'

/-- A factor on the left can be estimated in operator norm. -/
theorem schatten_mul_le_left (p : ℕ) (C Y : Matrix n n ℂ) :
    schatten p (C * Y) ≤ ‖C‖ * schatten p Y := by
  induction p generalizing C Y with
  | zero => exact schatten_zero_mul_le C Y
  | succ p ih =>
    refine le_of_pow_le_pow_left₀ (pow_ne_zero (p + 2) two_ne_zero)
      (mul_nonneg (norm_nonneg _) (schatten_nonneg _ _)) ?_
    have e1 : ((C * Y)ᴴ * (C * Y)) = Yᴴ * (Cᴴ * C * Y) := by
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    have e2 : schatten p (Y * Yᴴ) = schatten (p + 1) Y ^ 2 := by
      rw [← schatten_conjTranspose (p + 1) Y, schatten_succ_sq, Matrix.conjTranspose_conjTranspose]
    rw [schatten_pow, e1, trace_mul_pow_comm, mul_assoc]
    refine (re_trace_pow_le p _).trans ?_
    rw [pow_succ' 2 (p + 1), pow_mul]
    refine pow_le_pow_left₀ (schatten_nonneg _ _) ((ih _ _).trans_eq ?_) _
    rw [e2, Matrix.l2_opNorm_conjTranspose_mul_self]
    ring

/-- A factor on the right can be estimated in operator norm. -/
theorem schatten_mul_le_right (p : ℕ) (Y C : Matrix n n ℂ) :
    schatten p (Y * C) ≤ schatten p Y * ‖C‖ := by
  rw [← schatten_conjTranspose, Matrix.conjTranspose_mul, mul_comm, ← schatten_conjTranspose p Y,
    ← Matrix.l2_opNorm_conjTranspose C]
  exact schatten_mul_le_left p _ _

/-- Hölder's inequality for a word followed by a contraction. -/
theorem norm_trace_prod_mul_le (p : ℕ) {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1)
    (L : List (Matrix n n ℂ)) (hL : L.length = 2 ^ (p + 1)) :
    ‖(L.prod * C).trace‖ ≤ (L.map (schatten p)).prod := by
  match L, hL with
  | [], hL => exact absurd hL.symm (pow_ne_zero _ two_ne_zero)
  | A :: L, hL =>
    have h := norm_trace_prod_le p ((C * A) :: L) (by simpa using hL)
    rw [Matrix.trace_mul_comm, List.prod_cons, ← mul_assoc, ← List.prod_cons]
    refine h.trans ?_
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul_of_nonneg_right ?_ (prod_schatten_nonneg p L)
    refine (schatten_mul_le_left p C A).trans ?_
    exact mul_le_of_le_one_left (schatten_nonneg _ _) hC

/-- The norm of the exponential of a self-adjoint matrix. -/
theorem schatten_exp_pow (p : ℕ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    schatten p (NormedSpace.exp X) ^ 2 ^ (p + 1) =
      (NormedSpace.exp ((2 ^ (p + 1) : ℕ) • X)).trace.re := by
  rw [schatten_pow, hX.exp.eq, ← sq, ← pow_mul, ← pow_succ', Matrix.exp_nsmul]

/-- The norm of the identity matrix. -/
theorem schatten_one_pow (p : ℕ) :
    schatten p (1 : Matrix n n ℂ) ^ 2 ^ (p + 1) = Fintype.card n := by
  rw [schatten_pow]
  simp

/-- The norm is at most the operator norm times the norm of the identity matrix. -/
theorem schatten_le_norm (p : ℕ) (Y : Matrix n n ℂ) :
    schatten p Y ≤ ‖Y‖ * schatten p (1 : Matrix n n ℂ) := by
  simpa using schatten_mul_le_left p Y 1

end SharedBath.Window
