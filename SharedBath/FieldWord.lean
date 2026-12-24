import SharedBath.FieldModel

/-!
# Words of heat kernels with insertions

The estimates for a model with fields expand `e^{-βH}` as a product of `N = 2 ^ (p + 1)` equal heat
kernels `E = e^{-(β/N)H}`, with bounded operators inserted between them. The inserted operators act
on `ℂ^n`, and they may depend on the levels `ν : O` of the modes: they are of the form
`∑ ν, L ν ⊗ |ν⟩⟨ν|`, which is the matrix `Matrix.blockDiagonal L`.

* A `Slot` is a pair of such operators `L`, `R`. It stands for the operator `L * E * R`.
* `word E w` is the product of the slots of the list `w`.
* `Slot.Weight` and `Slot.Plain` are the two kinds of bounds for a slot that are used.
* `Inserted W w w'` says that `w'` arises from `w` by an insertion of `W ⊗ g(ν)`, `|g| ≤ 1`, next to
  the heat kernel of one slot, and by relabelings of the levels in all slots.
-/

noncomputable section

namespace SharedBath

open scoped Matrix Kronecker symmDiff Matrix.Norms.L2Operator

/-- Two operators on `ℂ^n` that depend on the levels of the modes. -/
structure Slot (n O : Type) where
  L : O → Matrix n n ℂ
  R : O → Matrix n n ℂ

namespace Slot

variable {n O : Type} [Fintype n] [DecidableEq n] [Fintype O] [DecidableEq O]

/-- The operator `L * E * R` of a slot. -/
def op (E : Matrix (n × O) (n × O) ℂ) (S : Slot n O) : Matrix (n × O) (n × O) ℂ :=
  Matrix.blockDiagonal S.L * E * Matrix.blockDiagonal S.R

/-- A relabeling of the levels, separately on the two sides of the slot. -/
def relabel (S : Slot n O) (φ ψ : O → O) : Slot n O := ⟨S.L ∘ φ, S.R ∘ ψ⟩

/-- The insertion of `W ⊗ g(ν)` on the left of the heat kernel. -/
def insertLeft (S : Slot n O) (W : Matrix n n ℂ) (g : O → ℂ) : Slot n O :=
  ⟨fun ν => g ν • (S.L ν * W), S.R⟩

/-- The insertion of `W ⊗ g(ν)` on the right of the heat kernel. -/
def insertRight (S : Slot n O) (W : Matrix n n ℂ) (g : O → ℂ) : Slot n O :=
  ⟨S.L, fun ν => g ν • (W * S.R ν)⟩

/-- The number `c` bounds the slot `S` for the heat kernel `E`: its Schatten norm of exponent
`2 ^ (p + 1)` is at most `c` times that of `E`, also after relabelings, and the product of the norms
of `L` and `R` is at most `2 * c`. -/
structure Weight (p : ℕ) (E : Matrix (n × O) (n × O) ℂ) (S : Slot n O) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  norm_le : ∀ ν ν', ‖S.L ν‖ * ‖S.R ν'‖ ≤ 2 * c
  schatten_le : ∀ φ ψ, Window.schatten p ((S.relabel φ ψ).op E) ≤ c * Window.schatten p E

/-- The operators of the slot flip at most `t` checks altogether, and the product of their norms is
at most `c`. -/
structure Plain {I Λ Γ : Type} [Fintype I] [DecidableEq I] (M : SyndromeModel n I Λ Γ)
    (S : Slot n O) (c : ℝ) (t : ℕ) : Prop where
  norm_le : ∀ ν ν', ‖S.L ν‖ * ‖S.R ν'‖ ≤ c
  flip : ∃ tL tR : Finset I, tL.card + tR.card ≤ t ∧
    (∀ ν s, S.L ν * M.P s = M.P (s ∆ tL) * S.L ν) ∧
    ∀ ν s, S.R ν * M.P s = M.P (s ∆ tR) * S.R ν

end Slot

variable {n O : Type} [Fintype n] [DecidableEq n] [Fintype O] [DecidableEq O]

/-- The product of the operators of the slots in `w`. -/
def word (E : Matrix (n × O) (n × O) ℂ) (w : List (Slot n O)) : Matrix (n × O) (n × O) ℂ :=
  (w.map (Slot.op E)).prod

/-- The word `w'` arises from `w` by a relabeling of the levels in every slot, and by the insertion
of `W ⊗ g(ν)` with a function `|g| ≤ 1` next to the heat kernel of one slot. -/
def Inserted (W : Matrix n n ℂ) (w w' : List (Slot n O)) : Prop :=
  ∃ (w₁ : List (Slot n O)) (S : Slot n O) (w₂ w₁' w₂' : List (Slot n O)) (φ ψ : O → O)
    (g : O → ℂ),
    w = w₁ ++ S :: w₂ ∧
    List.Forall₂ (fun S S' => ∃ φ ψ : O → O, S' = S.relabel φ ψ) w₁ w₁' ∧
    List.Forall₂ (fun S S' => ∃ φ ψ : O → O, S' = S.relabel φ ψ) w₂ w₂' ∧
    (∀ ν, ‖g ν‖ ≤ 1) ∧
    (w' = w₁' ++ (S.relabel φ ψ).insertLeft W g :: w₂' ∨
      w' = w₁' ++ (S.relabel φ ψ).insertRight W g :: w₂')

/-- The heat kernel `e^{-εH}` of a model for `ε = β / 2 ^ (p + 1)`. -/
def heat {I Λ Γ : Type} [Fintype I] [DecidableEq I] [Fintype Λ] (M : SyndromeModel n I Λ Γ)
    (β : ℝ) (p : ℕ) : Matrix n n ℂ :=
  NormedSpace.exp (-((β / 2 ^ (p + 1) : ℝ) : ℂ) • M.H)

end SharedBath
