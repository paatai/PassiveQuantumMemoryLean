import SharedBath

/-!
# The main theorem for every choice of the vertex shifts

In Step 1 of Hayden's construction the vertices of the code are shifted. His paper proves that
suitable shifts exist (Proposition 2.4), and his Lean formalization takes some suitable shifts with
the axiom of choice, `bdlLLLPerturbation`. The memory in `SharedBath.uniform_storage` is built with
these shifts.

This script checks that the theorem holds for all suitable shifts. It copies each definition and
each proof behind `uniform_storage` that depends on `bdlLLLPerturbation`, with the shifts as a
parameter `S`, and the kernel checks each copy. Only the shifts and the two lemmas that unfold them
are replaced by hand. The last theorem in this file, `uniform_storage_of_shifts`, is
`uniform_storage` for every `S`. Its constants may depend on `S`, which is part of the code
construction.

Run it with `lake env lean scripts/AllShifts.lean`. It takes less than a minute. If the kernel
rejects a copy, then Lean reports an error.
-/

open Lean Meta Elab Command

namespace AllShifts

/-! ## The shifts as a parameter -/

/-- A choice of suitable shifts for each code that has some. The shifts `c` are suitable for the
code `B`, `ValidLLLSphericalCapPerturbation B c`, if

* each shift has length `1000 Λ`;
* each edge between a check and one of its qubits has a length between `68.5 Λ` and `2001 Λ`;
* in each triangle of an `X`-check, a qubit and a `Z`-check, each vertex has distance at least
  about `1.414 Λ` from the opposite edge;
* a unit ball meets at most `5595` triangles, and it contains at most `5595` vertices of each of the
  three kinds.

The paper also asks that the shifts lie on three caps of a sphere. This is not needed here. The
paper's bound for the distances in a triangle is `1.4 Λ`, but by its proof of Proposition 2.4 they
are above `480 Λ` for shifts on these caps. -/
structure Shifts where
  shift : ∀ B : BundledCSSCode3D, (∃ c, ValidLLLSphericalCapPerturbation B c) →
    (B.Q → Point3D) × (B.M_Z → Point3D) × (B.M_X → Point3D)
  valid : ∀ B h, ValidLLLSphericalCapPerturbation B (shift B h)

instance : Nonempty Shifts := ⟨⟨fun _ h => h.choose, fun _ h => h.choose_spec⟩⟩

open Classical in
/-- This replaces `bdlLLLPerturbation`. The formalization proves that each code to which the
construction applies Step 1 has suitable shifts, so the second case does not occur there. -/
noncomputable def shiftOf (S : Shifts) (B : BundledCSSCode3D) :
    (B.Q → Point3D) × (B.M_Z → Point3D) × (B.M_X → Point3D) :=
  if h : ∃ c, ValidLLLSphericalCapPerturbation B c then S.shift B h
  else (fun _ => fallbackCapShift 0, fun _ => fallbackCapShift 1, fun _ => fallbackCapShift 2)

/-- This replaces `bdlLLLPerturbation_spec_of_exists`. -/
theorem shiftOf_valid (S : Shifts) (B : BundledCSSCode3D)
    (h : ∃ c, ValidLLLSphericalCapPerturbation B c) :
    ValidLLLSphericalCapPerturbation B (shiftOf S B) := by
  rw [shiftOf, dite_eq_left h]
  exact S.valid B h

open WeldedHierarchy in
/-- This replaces `bdlLLLPerturbation_abs_le`. -/
theorem shiftOf_abs_le (S : Shifts) (B : BundledCSSCode3D) :
    (∀ q a, |(shiftOf S B).1 q a| ≤ 1000 * (bdlLambda : ℝ)) ∧
    (∀ z a, |(shiftOf S B).2.1 z a| ≤ 1000 * (bdlLambda : ℝ)) ∧
    (∀ x a, |(shiftOf S B).2.2 x a| ≤ 1000 * (bdlLambda : ℝ)) := by
  by_cases h : ∃ c, ValidLLLSphericalCapPerturbation B c
  · obtain ⟨h1, h2, h3, -⟩ := shiftOf_valid S B h
    have hR : bdlCapRadius = 1000 * (bdlLambda : ℝ) := by
      norm_num [bdlCapRadius, bdlAlpha, bdlAlphaNat]
    have h0 : (0 : ℝ) ≤ 1000 * bdlLambda := by positivity
    rw [hR] at h1 h2 h3
    exact ⟨fun q => abs_le_of_distSq3D_origin_eq _ _ h0 (h1 q),
      fun z => abs_le_of_distSq3D_origin_eq _ _ h0 (h2 z),
      fun x => abs_le_of_distSq3D_origin_eq _ _ h0 (h3 x)⟩
  · rw [shiftOf, dite_eq_right h]
    exact ⟨fun _ => abs_fallbackCapShift_le 0, fun _ => abs_fallbackCapShift_le 1,
      fun _ => abs_fallbackCapShift_le 2⟩

/-- The declarations that are replaced by hand: the shifts, and the two lemmas that unfold them. -/
def byHand : List (Name × Name) := [(``bdlLLLPerturbation, ``shiftOf),
  (``bdlLLLPerturbation_spec_of_exists, ``shiftOf_valid),
  (``WeldedHierarchy.bdlLLLPerturbation_abs_le, ``shiftOf_abs_le)]

/-! ## Copying the declarations -/

/-- The constants that occur in a declaration. A constructor and a recursor are parts of their
inductive type. -/
def parts (env : Environment) : ConstantInfo → NameSet
  | .inductInfo v => v.ctors.foldl (init := v.type.getUsedConstantsAsSet) fun s c =>
      s ++ (env.find? c).get!.type.getUsedConstantsAsSet
  | .ctorInfo v => .ofList [v.induct]
  | .recInfo v => .ofList v.all
  | c => c.getUsedConstantsAsSet

/-- All constants on which `n` depends, in an order in which each one comes after its parts. -/
partial def visit (env : Environment) (n : Name) : StateM (NameSet × Array ConstantInfo) Unit := do
  if (← get).1.contains n then return
  modify fun (seen, out) => (seen.insert n, out)
  let some c := env.find? n | return
  for m in parts env c do visit env m
  modify fun (seen, out) => (seen, out.push c)

/-- Replace each constant `c` in `e` that has a new name `c'` by `c' S`. -/
partial def subst (new : Name → Option Name) (S e : Expr) : Expr :=
  e.replace fun
    | .const n us => (new n).map fun n' => .app (.const n' us) S
    | .proj n i b => (new n).map fun n' => .proj n' i (subst new S b)
    | _ => none

/-- Add the copy of `c` with the parameter `S`. The kernel checks it. -/
def copy (new : Name → Option Name) (c : ConstantInfo) : MetaM Unit :=
  withLocalDeclD `S (mkConst ``Shifts) fun S => do
    let some name := new c.name | throwError "no new name for {c.name}"
    let type ← mkForallFVars #[S] (subst new S c.type)
    let value (e : Expr) := mkLambdaFVars #[S] (subst new S e)
    match c with
    | .thmInfo v => addDecl <| .thmDecl { v with
        name, type, value := ← value v.value, all := [name] }
    | .defnInfo v => addDecl <| .defnDecl { v with
        name, type, value := ← value v.value, all := [name] }
    | .inductInfo v =>
        let ctors ← v.ctors.mapM fun n => do
          let t := (← getConstInfo n).type
          return { name := `Copy ++ n, type := ← mkForallFVars #[S] (subst new S t) }
        addDecl <| .inductDecl v.levelParams (v.numParams + 1) [{ name, type, ctors }] false
    | .ctorInfo _ | .recInfo _ => pure ()
    | _ => throwError "cannot copy {c.name}"

/-- Copy all declarations behind `root` that depend on the shifts. The copy of `n` is `Copy.n`. -/
def copyAll (root : Name) : MetaM Unit := do
  let env ← getEnv
  let ((), (_, all)) := (visit env root).run ({}, #[])
  let mut dep : NameSet := .ofList (byHand.map (·.1))
  let mut todo : Array ConstantInfo := #[]
  for c in all do
    if !dep.contains c.name && (parts env c).any dep.contains then
      dep := dep.insert c.name
      todo := todo.push c
  let old := dep
  let new (n : Name) : Option Name :=
    if old.contains n then byHand.lookup n <|> some (`Copy ++ n) else none
  for c in todo do copy new c
  -- No copy depends on the shifts of the formalization.
  let ((), (seen, _)) := (visit (← getEnv) (`Copy ++ root)).run ({}, #[])
  if seen.any old.contains then throwError "a copy depends on the original declarations"
  logInfo m!"copied {todo.size} of the {all.size} declarations behind {root}"

run_meta copyAll ``SharedBath.uniform_storage

/-! ## The result -/

open SharedBath
open scoped ENNReal Matrix.Norms.L2Operator

/-- Theorem 1 of the note for all suitable shifts `S`. The definitions with a name `Copy.…` are the
definitions of the project with the shifts `S`. The other ones do not depend on the shifts. -/
theorem uniform_storage_of_shifts (S : Shifts) (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, ∃ k₀ : ℕ,
      (∀ k : ℕ, k₀ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G]
          (fac : Copy.SharedBath.LogicalFactorization S haydenCleaners k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ,
          diamondNorm (Copy.SharedBath.storageChannel S fac c β t - LinearMap.id) ≤
            min 2 (C * siteCount k * |t| * Real.exp (-11 * w k))) ∧
      (∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G]
          (fac : Copy.SharedBath.LogicalFactorization S haydenCleaners k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ, |t| ≤ Real.exp (4 * w k) →
          diamondNorm (Copy.SharedBath.storageChannel S fac c β t - LinearMap.id) ≤
            Real.exp (-2 * w k)) :=
  Copy.SharedBath.uniform_storage S R d₀

#print axioms uniform_storage_of_shifts

-- Two of the copies: the replacement step of the construction (Steps 1 and 2) with the shifts `S`,
-- and the Hamiltonian `H₀`.
#print Copy.bdlStepX
#print Copy.SharedBath.H0

end AllShifts
