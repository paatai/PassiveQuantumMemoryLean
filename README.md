# Low-temperature stability of a passive quantum memory: a Lean 4 formalization

This repository is a Lean 4 + Mathlib formalization of the four theorems of the note
*Low-temperature stability of a three-dimensional passive quantum memory in a shared bath*, curated
by Paata Ivanisvili (December 2026). The note concerns Patrick Hayden's three-dimensional passive
quantum memory.

| Theorem of the note | Lean theorem | File |
|---|---|---|
| 1. Uniform storage with a shared bath | `SharedBath.uniform_storage` | [`SharedBath/Main.lean`](SharedBath/Main.lean) |
| 2. Bare observables on the low-energy band | `SharedBath.band_observables` | [`SharedBath/BandObservables.lean`](SharedBath/BandObservables.lean) |
| 3. Oscillator fields | `SharedBath.oscillator_storage` | [`SharedBath/Oscillators.lean`](SharedBath/Oscillators.lean) |
| 4. Failure for a product of thermal states | `SharedBath.product_state_failure` | [`SharedBath/ProductFailure.lean`](SharedBath/ProductFailure.lean) |

* **Axioms:** each theorem depends on `propext`, `Classical.choice` and `Quot.sound`, the three
  standard axioms of Lean, and on no other axiom. The sources declare no axioms and contain no
  `sorry`, `admit`, `native_decide`, `implemented_by` or `extern`.
* **Scope:** the four theorems are formalized in full. The other results of the note are not, in
  particular the proposition "Thermal drift" and the statements in the sections on dissipative
  evolution and on limits of the bath. The same holds for two estimates that the note derives from
  the theorems: the bound `C √(N|t|) e^{−5w}` after Theorem 3, and the bound for the leakage out of
  the band after the proof of Theorem 2. The proofs of the four theorems use none of these results.

## Theorem 1: uniform storage with a shared bath

The note:

> There are constants `J_* > 0`, `C < ∞` and `k₀` depending only on `R, d₀` and the code
> construction such that if `k ≥ k₀` and `max_i ‖V_i‖ ≤ J_*`, then
>
> `‖N_t − id‖_⋄ ≤ min{2, C N |t| e^{−11w}}` for `750 ≤ β ≤ ∞`.
>
> In particular, the error is at most `e^{−2w}` for `|t| ≤ e^{4w}` and all sufficiently large `k`.
> The constants are independent of the dimension and spectrum of the bath.

Lean:

```lean
theorem uniform_storage (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, ∃ k₀ : ℕ,
      (∀ k : ℕ, k₀ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization haydenCleaners k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ,
          diamondNorm (storageChannel fac c β t - LinearMap.id) ≤
            min 2 (C * siteCount k * |t| * Real.exp (-11 * w k))) ∧
      (∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
        ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization haydenCleaners k G)
          (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
          (ι : Type) [Fintype ι] (c : Coupling k b ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
        ∀ β : ℝ≥0∞, 750 ≤ β → ∀ t : ℝ, |t| ≤ Real.exp (4 * w k) →
          diamondNorm (storageChannel fac c β t - LinearMap.id) ≤ Real.exp (-2 * w k))
```

| Note | Lean | Remark |
|---|---|---|
| "constants … depending only on `R, d₀` and the code construction" | `(R d₀ : ℕ)`, then `∃ Jstar`, `∃ C`, `∃ k₀` before all other quantifiers | so the constants do not depend on `k`, the factorization, the bath, `H_B`, the `V_i`, `β` or `t` |
| "independent of the dimension and spectrum of the bath" | `b` and `c.HB` are quantified after the constants | |
| `J_* > 0`, `C < ∞` | `0 < Jstar`, `C : ℝ` | |
| `k ≥ k₀` | `k₀ ≤ k` | |
| the factorization `H_spin = A ⊗ G`, fixed before the perturbation | `(fac : LogicalFactorization haydenCleaners k G)`, quantified before the bath and the coupling | the theorem holds for every such factorization; one exists by `exists_logicalFactorization` |
| the bath `B`, a finite-dimensional Hilbert space | `(b : Type) [Fintype b] [Nonempty b]`, the space `ℂ^b` | |
| `H_B`, the self-adjoint `V_i`, their cubes, the incidence bound | `(c : Coupling k b ι R d₀)` | see the next table |
| `max_i ‖V_i‖ ≤ J_*` | `∀ i, ‖c.V i‖ ≤ Jstar` | operator norm |
| `750 ≤ β ≤ ∞` | `β : ℝ≥0∞` with `750 ≤ β` | `ℝ≥0∞ = [0, ∞]`, so `β = ∞` is included |
| `‖N_t − id‖_⋄` | `diamondNorm (storageChannel fac c β t - LinearMap.id)` | |
| `min{2, C N \|t\| e^{−11w}}` | `min 2 (C * siteCount k * \|t\| * Real.exp (-11 * w k))` | |
| "at most `e^{−2w}` for `\|t\| ≤ e^{4w}` and all sufficiently large `k`" | the second part, with its own threshold `k₁` | the same `Jstar` as in the first part |

## Theorem 2: bare observables on the low-energy band

The note:

> For `B = ℂ` and `k ≥ k₀`, assume the perturbation bounds of Theorem 1, decreasing `J_*` if
> necessary. Let `E₁ ≤ E₂ ≤ E₃ ≤ ⋯` be the eigenvalues of `H`, counted with multiplicity, and let
> `P` project onto the two lowest eigenstates. Then for `A₀ = X_dec, Z_dec`,
>
> `E₂ − E₁ ≤ C N e^{−45w/2}`, `‖[H, A₀] P‖ ≤ C N e^{−45w/2}`,
>
> `‖(U_t† A₀ U_t − A₀) P‖ ≤ C N |t| e^{−45w/2}`.
>
> Here `P` is the perturbed spectral projection, whereas `A₀` is fixed by the unperturbed decoder.

Lean:

```lean
theorem band_observables (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) [Fintype ι] (c : Coupling k Unit ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
      ∀ (m : ℕ) (e : OrderedEigenbasis c.hamiltonian (m + 2)),
        e.E 1 - e.E 0 ≤ C * siteCount k * Real.exp (-(45 / 2) * w k) ∧
        ∀ A₀ ∈ ({Xdec haydenCleaners k ⊗ₖ (1 : Matrix Unit Unit ℂ),
            Zdec haydenCleaners k ⊗ₖ (1 : Matrix Unit Unit ℂ)} :
            Set (Matrix (Spins k × Unit) (Spins k × Unit) ℂ)),
          ‖(c.hamiltonian * A₀ - A₀ * c.hamiltonian) * e.lowProjection‖ ≤
            C * siteCount k * Real.exp (-(45 / 2) * w k) ∧
          ∀ t : ℝ, ‖((evolution c.hamiltonian t)ᴴ * A₀ * evolution c.hamiltonian t - A₀) *
              e.lowProjection‖ ≤ C * siteCount k * |t| * Real.exp (-(45 / 2) * w k)
```

| Note | Lean | Remark |
|---|---|---|
| `B = ℂ` | the bath is `ℂ^Unit`, which is `ℂ` | `H_B` is a real number. It shifts all eigenvalues |
| `k ≥ k₀`, "the perturbation bounds of Theorem 1, decreasing `J_*` if necessary" | `k₀ ≤ k`, `(c : Coupling k Unit ι R d₀)`, `∀ i, ‖c.V i‖ ≤ Jstar` | the constants depend only on `R` and `d₀` |
| the eigenvalues `E₁ ≤ E₂ ≤ E₃ ≤ ⋯` of `H`, counted with multiplicity | `(e : OrderedEigenbasis c.hamiltonian (m + 2))` with `e.E 0 ≤ e.E 1 ≤ e.E 2 ≤ ⋯` | numbered from `0`. The dimension of the space is `m + 2` |
| `P`, the projection onto the two lowest eigenstates | `e.lowProjection`, the projection onto the span of `e.ψ 0` and `e.ψ 1` | see remark 6 |
| `A₀ = X_dec, Z_dec` | `A₀ ∈ {Xdec haydenCleaners k ⊗ₖ 1, Zdec haydenCleaners k ⊗ₖ 1}` | the operators on `H_spin ⊗ ℂ` |
| `E₂ − E₁` | `e.E 1 - e.E 0` | |
| `‖[H, A₀] P‖` | `‖(c.hamiltonian * A₀ - A₀ * c.hamiltonian) * e.lowProjection‖` | operator norm |
| `‖(U_t† A₀ U_t − A₀) P‖` | `‖((evolution c.hamiltonian t)ᴴ * A₀ * evolution c.hamiltonian t - A₀) * e.lowProjection‖` | for every `t : ℝ` |
| `C N e^{−45w/2}` | `C * siteCount k * Real.exp (-(45 / 2) * w k)` | |

## Theorem 3: oscillator fields

The note:

> In Theorem 1 one may enlarge the bath by finitely many harmonic modes and add to `H` the terms
>
> `H_f + ∑_i P_i ⊗ D_i ⊗ X_i`, `H_f = ∑_r ω_r a_r† a_r`, `X_i = ∑_r u_{ir} (a_r + a_r†)`.
>
> Here `ω_r > 0`, `u_{ir}` are real, `P_i` are Hermitian spin Pauli strings, and `D_i` are Hermitian
> contractions on `B`. Assign cubes to all contacts together with the same range and incidence
> bounds. Assume
>
> `sup_i ∑_{j,r} |u_{ir} u_{jr}| / ω_r ≤ J_*`, `sup_i ∑_r u_{ir}² ≤ M₀ < ∞`.
>
> After decreasing `J_*` if necessary one has
>
> `‖N_t − id‖_⋄ ≤ min{2, C N |t| e^{−10w}}` for `750 ≤ β ≤ ∞`,
>
> where `C` may also depend on `M₀`. No uniform lower bound on frequencies or upper bound on the
> number of modes is required.

Lean:

```lean
theorem oscillator_storage (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ k₀ : ℕ, ∀ M₀ : ℝ, ∃ C : ℝ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization haydenCleaners k G)
        (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
        (ι κ r : Type) [Fintype ι] [Fintype κ] [Fintype r] [DecidableEq r]
        (c : FieldCoupling k b ι κ r R d₀),
        (∀ i, ‖c.V i‖ ≤ Jstar) → (∀ i, ∑ j, ∑ s, |c.u i s * c.u j s| / c.ω s ≤ Jstar) →
        (∀ i, ∑ s, c.u i s ^ 2 ≤ M₀) →
      ∀ (I : Type) (e : Eigenbasis c.hamiltonian I) (β : ℝ≥0∞), 750 ≤ β → ∀ t : ℝ,
        diamondNorm (fieldStorageChannel fac e β t - LinearMap.id) ≤
          min 2 (C * siteCount k * |t| * Real.exp (-10 * w k))
```

| Note | Lean | Remark |
|---|---|---|
| "finitely many harmonic modes" | `(r : Type) [Fintype r]`. The space of the modes is `ℓ²(r → ℕ)` | a basis vector is given by the occupation numbers of the modes |
| `H_f = ∑_r ω_r a_r† a_r`, `ω_r > 0` | `c.modeHamiltonian`, `c.ω_pos` | |
| `X_i = ∑_r u_{ir} (a_r + a_r†)`, `u_{ir}` real | `c.field i`, `c.u : κ → r → ℝ` | |
| the Hermitian spin Pauli strings `P_i` | `c.P i = c.phase i • pauli (c.string i)`, `c.norm_phase`, `c.P_hermitian` | a product of Pauli matrices times a number of modulus one |
| the Hermitian contractions `D_i` on `B` | `c.D i`, `c.D_hermitian`, `c.norm_D_le` | |
| "Assign cubes to all contacts together with the same range and incidence bounds" | `c.corner` and `c.side` on `ι ⊕ κ`, `c.side_le`, `c.V_supported`, `c.string_supported`, `c.multiplicity` | the bound `d₀` counts the cubes of the `V_i` and of the field contacts together |
| `H = H₀ + H_B + ∑_i V_i + H_f + ∑_i P_i ⊗ D_i ⊗ X_i` | `c.hamiltonian`, the closure of `c.finiteHamiltonian` | see remark 7 |
| `sup_i ∑_{j,r} \|u_{ir} u_{jr}\| / ω_r ≤ J_*` | `∀ i, ∑ j, ∑ s, \|c.u i s * c.u j s\| / c.ω s ≤ Jstar` | |
| `sup_i ∑_r u_{ir}² ≤ M₀ < ∞` | `∀ i, ∑ s, c.u i s ^ 2 ≤ M₀` with `M₀ : ℝ` | |
| "After decreasing `J_*` if necessary", "`C` may also depend on `M₀`" | `∃ Jstar`, `∃ k₀`, `∀ M₀`, `∃ C`, in this order | so `J_*` and `k₀` do not depend on `M₀` |
| `ρ` and `U_t`, `750 ≤ β ≤ ∞` | `(I : Type) (e : Eigenbasis c.hamiltonian I)`, `β : ℝ≥0∞` with `750 ≤ β` | `ρ` and `U_t` are defined by an orthonormal basis of eigenvectors of `H`. There is one, and all of them give the same channel, see remark 7 |
| "The channel in this theorem traces out the modes as well" | `fieldStorageChannel fac e β t` | see remarks 5 and 7 |
| "No uniform lower bound on frequencies or upper bound on the number of modes" | `r` and `c.ω` are quantified after the constants | |

## Theorem 4: failure for a product of thermal states

The note:

> Fix any finite `β ≥ 750`. There are finite baths and Hamiltonians of the form `H₀ + H_B + ∑_i V_i`
> with `max_i ‖V_i‖ → 0` and `Tr_spin V_i = 0` for each `i` with the following property. Replace `ρ`
> in the write by `ρ_β(H₀) ⊗ ρ_β(H_B)` and retain all the spins at readout. For some `t_*` and bath
> dimension both bounded by polynomials in `N`, the resulting channel `M_{t_*}` satisfies
>
> `inf_σ ‖M_{t_*} − (τ ↦ Tr(τ) σ)‖_⋄ = o(1)`,
>
> where `σ` ranges over spin states.

Lean:

```lean
theorem product_state_failure :
    ∃ R d₀ : ℕ, ∀ β : ℝ≥0∞, 750 ≤ β → β < ∞ →
      ∃ (b ι : ℕ → Type) (_ : ∀ k, Fintype (b k)) (_ : ∀ k, DecidableEq (b k))
        (_ : ∀ k, Nonempty (b k)) (_ : ∀ k, Fintype (ι k))
        (c : ∀ k, Coupling k (b k) (ι k) R d₀) (t : ℕ → ℝ),
        Tendsto (fun k => ⨆ i, ‖(c k).V i‖) atTop (𝓝 0) ∧
        (∀ k i, partialTraceLeft ((c k).V i) = 0) ∧
        (∃ C p : ℕ, ∀ k, 0 ≤ t k ∧ t k ≤ C * (siteCount k : ℝ) ^ p ∧
          Fintype.card (b k) ≤ C * siteCount k ^ p) ∧
        ∀ (G : ℕ → Type) [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
          (fac : ∀ k, LogicalFactorization haydenCleaners k (G k)),
          Tendsto (fun k => ⨅ σ : {σ : Matrix (Spins k) (Spins k) ℂ // IsState σ},
            diamondNorm (productChannel (fac k) (c k) β (t k) - replacement σ.1)) atTop (𝓝 0)
```

| Note | Lean | Remark |
|---|---|---|
| "Fix any finite `β ≥ 750`" | `∀ β : ℝ≥0∞, 750 ≤ β → β < ∞ →` | |
| "There are finite baths and Hamiltonians of the form `H₀ + H_B + ∑_i V_i`" | for each `k` a finite type `b k` and a coupling `c k : Coupling k (b k) (ι k) R d₀` | the limits in the theorem are limits `k → ∞` |
| the range `R` and the incidence bound `d₀` | `∃ R d₀ : ℕ` before all other quantifiers | see remark 8 |
| `max_i ‖V_i‖ → 0` | `Tendsto (fun k => ⨆ i, ‖(c k).V i‖) atTop (𝓝 0)` | |
| `Tr_spin V_i = 0` | `partialTraceLeft ((c k).V i) = 0` | |
| "Replace `ρ` in the write by `ρ_β(H₀) ⊗ ρ_β(H_B)` and retain all the spins at readout" | `productChannel fac c β t` | `M_t(τ) = Tr_B[U_t (τ ⊗ Tr_A ρ) U_t†]` |
| "For some `t_*` and bath dimension both bounded by polynomials in `N`" | `t : ℕ → ℝ` and `∃ C p : ℕ, ∀ k, …` | the times are nonnegative |
| `inf_σ ‖M_{t_*} − (τ ↦ Tr(τ) σ)‖_⋄ = o(1)`, "where `σ` ranges over spin states" | `Tendsto (fun k => ⨅ σ : {σ // IsState σ}, …) atTop (𝓝 0)` with `replacement σ` | for every sequence of factorizations `H_spin = A ⊗ G` as in Theorem 1 |

## The objects

[H] is Hayden's paper, as in the note. `K` stands for `haydenCleaners`, see remark 3.

| Note | Lean | File |
|---|---|---|
| `Λ = 5.4·10²⁴`, `L = Λ^{2k+4}` | `sideLength k`, with `sideLength_eq` | `Memory.lean` |
| `N = L³` | `siteCount k = sideLength k ^ 3` | `Memory.lean` |
| `w = (27/16)^k` | `w k` | `Memory.lean` |
| the open cubic lattice `{0,…,L−1}³` | `Site k = Fin 3 → Fin (sideLength k)` | `Memory.lean` |
| a fixed number of spin slots per site; the spin space | `Slots`, `Spins k = Site k → Slots`, the space `ℂ^(Spins k)` | `Memory.lean` |
| the checks `Q_j = (1 − S_j)/2`, `j ∈ I`: the welded code at level `m = 2k+2`, and a pin on each unused slot | `Q k j`, `j : Check k` | `Memory.lean` |
| `H₀ = ∑_j Q_j` | `H0 k` | `Memory.lean` |
| the joint projections `P_s^syn` | `Psyn k s`, `s : Syndrome k = Check k → Bool` | `Memory.lean` |
| the parity functions `ψ_m`, `ψ_m^∨` of [H, Def. 5.2] | `psiZ K k`, `psiX K k`, through `multiscaleParityRuleDual k` and `multiscaleParityRulePrimal k` | `Memory.lean`, `Decoder.lean` |
| the local cleaners of [H, Lemmas 4.1 and 4.2] | `haydenCleaners`, through `cylinderRule` and `starRule` | `HaydenCleaners.lean` |
| the logical Pauli strings `Z̄`, `X̄` | `Zbar k`, `Xbar k` | `Memory.lean` |
| `Z_dec = Z̄ ∑_s (−1)^{ψ_m(s_Z)} P_s^syn` and `X_dec = X̄ ∑_s (−1)^{ψ_m^∨(s_X)} P_s^syn` | `Zdec K k`, `Xdec K k` | `Memory.lean` |
| `H_spin = A ⊗ G`, `A ≃ ℂ²`, where `Z_dec`, `X_dec` act as the Pauli matrices on `A` | `LogicalFactorization K k G`: a unitary `W : ℂ² ⊗ ℂ^G → ℂ^(Spins k)` with `W† Z_dec W = Z ⊗ 1` and `W† X_dec W = X ⊗ 1` | `Memory.lean` |
| `V_i` "is supported on the spins of a cube of side at most `R` and on an arbitrary part of `B`" | `SupportedOn`, `Coupling.corner`, `Coupling.side`, `Coupling.side_le`, `Coupling.supported` | `Bath.lean` |
| "a site lies in at most `d₀` assigned cubes, counting repeated cubes with multiplicity" | `Coupling.multiplicity` | `Bath.lean` |
| `H = H₀ + H_B + ∑_i V_i` | `Coupling.hamiltonian` | `Bath.lean` |
| `ρ = e^{−βH}/Tr e^{−βH}`; at `β = ∞` the normalized projection onto the lowest eigenspace | `gibbs H β`, with `gibbsWeight` and `groundProjection` | `Bath.lean` |
| `U_t = e^{−itH}` | `evolution H t` | `Bath.lean` |
| `N_t(τ) = Tr_{GB}[U_t (τ ⊗ Tr_A ρ) U_t†]` | `storageChannel fac c β t`, through `swapEvolveRead` | `Channel.lean` |
| the diamond norm "without a factor of `1/2`" | `diamondNorm Φ`, the supremum of `‖(Φ ⊗ id_n)(X)‖₁` over all `n` and all `X` with `‖X‖₁ ≤ 1` | `Channel.lean` |
| the Schatten norm `‖·‖₁` | `traceNorm M = ∑ √(eigenvalues of M†M)` | `Channel.lean` |
| the eigenvalues `E₁ ≤ E₂ ≤ ⋯` of `H`, eigenvectors, the projection `P` | `OrderedEigenbasis H m`, `OrderedEigenbasis.lowProjection` | `LowEnergy.lean` |
| the contacts of Theorem 3 and their data | `FieldCoupling k b ι κ r R d₀` | `Fields.lean` |
| `a_r`, `a_r†`, `H_f`, `X_i` | `annihilation`, `creation`, `modeHamiltonian`, `field`, on finite combinations of the vectors `\|ν⟩`, `ν : r → ℕ` | `Fields.lean` |
| `H` with the terms of Theorem 3 | `FieldCoupling.hamiltonian`, a closed unbounded operator in `ℓ²((Spins k × b) × (r → ℕ))` | `Fields.lean` |
| `ρ` and `U_t` for this `H` | `Eigenbasis.gibbs`, `Eigenbasis.evolution` | `Fields.lean` |
| `N_t(τ) = Tr_{GBF}[U_t (τ ⊗ Tr_A ρ) U_t†]`, where `F` is the space of the modes | `fieldStorageChannel fac e β t`, through `swapEvolveTrace` | `Fields.lean` |
| `M_t(τ) = Tr_B[U_t (τ ⊗ Tr_A ρ) U_t†]` with `ρ = ρ_β(H₀) ⊗ ρ_β(H_B)` | `productChannel fac c β t`, through `swapEvolveKeep` | `ProductState.lean` |
| spin states `σ`, and the channel `τ ↦ Tr(τ) σ` | `IsState σ`, `replacement σ` | `ProductState.lean` |

Remarks on the modelling:

1. *Hilbert spaces.* A finite-dimensional Hilbert space is `ℂ^n` for a finite type `n`, and
   operators are matrices. `‖·‖` on matrices is the operator norm (`Matrix.Norms.L2Operator`).
2. *The memory.* The welded code, its placement on the lattice and the logical chains are taken from
   Hayden's Lean formalization of his memory,
   [`passive-quantum-memory`](https://github.com/pmhayden/passive-quantum-memory), which is a pinned
   dependency. `Memory.lean` uses these objects through their definitions. The labels in `Check k`
   that carry no check contribute `0` to `H₀`.

   One choice in the code is open in [H] too. In Step 1 of the construction the vertices are
   shifted, and [H, Prop. 2.4] proves that suitable shifts exist. Hayden's formalization takes some
   shifts with the required bounds on the edges, the triangles and their density, by
   `Classical.choose`, and the main theorems are about the code with these shifts. The script
   `scripts/AllShifts.lean` checks that the four theorems hold for all shifts with these bounds. It
   lists the bounds.
3. *The decoder.* The parity functions use local cleaners: chains that remove the violated checks on
   one cylinder or one star of the code. In `Decoder.lean` the cleaners are a parameter `K`. The
   main theorems are about `haydenCleaners`, the explicit rule of [H, Lemmas 4.1 and 4.2]. The rule
   compares three candidates on a cylinder and two on a star. It takes the one with the smallest
   export to the neighbours, counted as in [H], and in a tie the first one. [H] leaves two details
   of the rule open, the base point on the rim of a cylinder and the canonical corner segments. The
   Lean definition fixes them, where necessary by `Classical.choose`. The theorems
   `uniform_storage_of_cleaners`, `band_observables_of_cleaners`, `oscillator_storage_of_cleaners`
   and `product_state_failure_of_cleaners` are the four theorems for all cleaners with the syndrome
   and the export bound that the two lemmas state, so they cover every choice of these details.

   Hayden's formalization takes some cleaners with these properties by `Classical.choose`. For this
   reason the decoder is defined in this repository. Except for the cleaners, the definitions are
   the ones of his formalization.
4. *Cubes.* `boxCube x l` is the set of the sites `y` with `x_μ ≤ y_μ < x_μ + l` for `μ = 1, 2, 3`.
   The corner `x` is a site of the lattice, the side `l` is between `1` and `R` and counts sites,
   and the cube is cut off at the boundary of the lattice. Another convention changes only the
   values of `R` and `d₀`.
5. *The channels.* `swapEvolveRead F U ρ` is the map `τ ↦ Tr_C [U (τ ⊗ Tr_A ρ) U†]`, where the
   unitary `F` identifies `A ⊗ C` with the total space and `C = G ⊗ B`. In Theorem 3 the map is
   `swapEvolveTrace`, where `C` also contains the infinite-dimensional space of the modes. In
   Theorem 4 the map is `swapEvolveKeep`, with the partial trace over `B` in place of the one
   over `C`.
6. *The two lowest eigenstates.* An `OrderedEigenbasis` consists of the eigenvalues in increasing
   order and of an orthonormal basis of eigenvectors. If eigenvalues coincide, then there are
   several such bases, and Theorem 2 holds for each of them.
7. *The modes.* With modes, `H` is an unbounded operator. It is defined on the finite combinations
   of the vectors `|x⟩ ⊗ |ν⟩`, where `ν` gives the occupation numbers, and
   `FieldCoupling.hamiltonian` is the closure of this operator. It is self-adjoint and has an
   orthonormal basis of eigenvectors, an `Eigenbasis`. The operator `U_t` multiplies the eigenvector
   of energy `E` by `e^{−itE}`, and `ρ` multiplies it by `e^{−βE} / Tr e^{−βH}`. At `β = ∞`, `ρ` is
   the normalized projection onto the lowest eigenspace. The channel does not depend on the choice
   of the eigenbasis. The partial trace over `G ⊗ B ⊗ F` is the sum of the matrix elements in the
   standard basis, and this sum converges.
8. *The constants.* The note states Theorems 2 and 3 with the constants of Theorem 1, "decreasing
   `J_*` if necessary". In Lean each theorem has its own constants. The smallest `J_*` and the
   largest `k₀` and `C` work for the three theorems together. Theorem 4 asserts that there are a
   range `R` and an incidence bound `d₀`, the same for all `k` and `β`. It then holds for all larger
   values too, since a coupling for `R` and `d₀` is also one for larger values.

These theorems confirm that the definitions mean what they should:

| Lean theorem | Statement |
|---|---|
| `Q_eq`, `Q_mul_comm` | each check is `0` or `(1 − S)/2` with `S` a product of Pauli matrices `X` or of Pauli matrices `Z`, and the checks commute |
| `Q_mul_Psyn`, `Psyn_mul_Psyn`, `sum_Psyn`, `H0_mul_Psyn` | the `P_s^syn` are the joint spectral projections of the checks, and `H₀` counts the violated checks |
| `cylinderRule_valid`, `starRule_valid` | the cleaners of the explicit rule have the syndrome and the export bound that [H, Lemmas 4.1 and 4.2(i)] state |
| `existsUnique_isCylinderBase`, `existsUnique_isStarBase` | in each step of the construction, each local syndrome of a chain has exactly one chain from which the rule starts, so the rule determines the cleaners once the two details of remark 3 are fixed |
| `uniform_storage_of_cleaners`, `band_observables_of_cleaners`, `oscillator_storage_of_cleaners`, `product_state_failure_of_cleaners` | the four theorems for all cleaners with this syndrome and this bound |
| `exists_logicalFactorization` | for every `k` there is a factorization `H_spin = A ⊗ G` as above |
| `LogicalFactorization.exists_check` | in every such factorization, each check has the form `1 ⊗ q` and so acts on `G` |
| `Zdec_isHermitian`, `Zdec_mul_self`, `Xdec_isHermitian`, `Xdec_mul_self`, `Xdec_mul_Zdec` | `Z_dec` and `X_dec` are self-adjoint unitaries that anticommute |
| `gibbs_posSemidef`, `trace_gibbs` | `gibbs H β` is a density matrix for every `0 ≤ β ≤ ∞` |
| `tendsto_gibbs_top` | the state at `β = ∞` is the limit of the Gibbs states as `β → ∞` |
| `isLUB_diamondNorm` | the set in the definition of `diamondNorm` is bounded, so its `sSup` is the least upper bound |
| `exists_orderedEigenbasis` | every self-adjoint matrix has an ordered eigenbasis |
| `FieldCoupling.isSelfAdjoint_hamiltonian`, `FieldCoupling.exists_eigenbasis` | the Hamiltonian of Theorem 3 is self-adjoint and has an orthonormal basis of eigenvectors |
| `Eigenbasis.summable_gibbsWeight` | for this Hamiltonian the partition function is finite for every `0 < β ≤ ∞` |
| `fieldStorageChannel_summable` | if the partition function is finite, then the sums that define the partial trace in `fieldStorageChannel` converge |
| `fieldStorageChannel_independent` | all orthonormal bases of eigenvectors of the Hamiltonian give the same channel |

## The proofs

The statements are the note's. The proofs follow its plan, but some steps are carried out
differently. These changes do not affect the statements.

### Theorem 1

1. *Pauli decomposition* (`Coupling*.lean`). Each `V_i` is a sum of products of a Pauli operator on
   the spins and an operator on the bath. A Pauli operator flips a fixed set of checks, so `H`
   becomes an operator that hops between syndromes (`SyndromeModel` in `Syndrome.lean`).
2. *Window bound* (`Window*.lean`). For the Gibbs state at inverse temperature `β ≥ 750`, the
   probability that all checks of a realizable set `∂g` are violated is at most
   `e^{−750 · (499/500) · |∂g|}`, with a corresponding bound if some of them are left out. As in the
   note, the proof compares the partition function with the one in which the checks of `∂g` are
   reversed, and closes this comparison by continuity in the coupling strength. The note proves the
   comparison by selecting connected components of space-time histories. The Lean proof expands the
   Gibbs state in an imaginary-time window of length `750`, with Hölder's inequality for Schatten
   norms, and gets the comparison from the Peierls–Bogoliubov inequality. This needs a choice of
   signs, the *gauge*, that makes the reversed Hamiltonian close to the original one
   (`SyndromeData.GaugeBound`).
3. *Gauge* (`Cleaner*.lean`, `Tower*.lean`, `Gauge*.lean`). The gauge is defined by a local recovery
   chain for each syndrome. The chain is built on the graph of all the checks at all levels of the
   decoder, as in Lemma 5 of the note ("Restriction of trajectories"). The total probability of the
   terms whose sign is wrong is at most a constant times `|∂g|`.
4. *Rare event* (`Percolation.lean`, `RareEvent.lean`). The decoder sign changes as it should under
   a local Pauli operator, except when a check at the bottom of the hierarchy is violated before or
   after the operator acts. By the window bound and a count of connected sets, this has probability
   at most `C e^{−22w}`. The note obtains `e^{−22w}` from its component expansion.
5. *Storage* (`Storage.lean`, `Diamond.lean`, `Main.lean`). The rare event bounds the commutators of
   `H` with `X_dec`, `Z_dec` and their product in the state `ρ` by `C N e^{−11w}`. Integration over
   time gives the diamond norm bound. The case `β = ∞` is a limit.

### Theorem 2

The proof follows the note (`BulkGap*.lean`, `LowBand.lean`, `BandObservables.lean`). In the Gibbs
states with `β ≥ 1500`, the commutators of `H` with `X_dec` and `Z_dec` are bounded by
`C N e^{−45w/2}`. The note gets this from the witness event of [H]. The Lean proof gets it from the
steps above, with an imaginary-time window of length `1500`. At `β = N²` each of the two lowest
eigenstates has weight at least `1/3` in the Gibbs state, and this gives the bounds on the range of
`P`. The proof uses the gap above the two lowest eigenvalues. The gap follows from the stability
theorem of [H], Theorem 7.4(ii), which is proved in `passive-quantum-memory`, and from a proof that
the ground space of `H₀` has dimension two.

### Theorem 3

1. *Cutoff* (`Cutoff.lean`, `FieldModel.lean`). Each mode is restricted to finitely many levels, and
   all estimates are uniform in their number. The matrix elements of the lowering operator are `√n`
   for the lower half of the levels `n` and decrease again above, so that the commutator with the
   adjoint has norm at most one.
2. *Fields* (`Field*.lean`). The steps 2 to 5 of Theorem 1 are repeated with the fields. The note
   expands in the fields and uses Wick's rule. The Lean proof moves a lowering or a raising operator
   once around the trace, through a product formula for the heat kernel. This replaces a field by a
   sum of bounded operators, inserted at other imaginary times, and the first condition on the
   `u_{ir}` bounds this sum. The same argument bounds the second moment of a field next to a
   projection onto a rare event.
3. *Limit* (`Cutoff*.lean`, `FieldChannel.lean`, `Oscillators.lean`). The channels with a cutoff
   converge to the channel of the theorem for `β < ∞`. The case `β = ∞` is a limit again.

### Theorem 4

The proof is the one of the note (`Clock*.lean`, `PerfectTransfer.lean`, `Depolarization.lean`,
`ProductFailure.lean`). A clock in the bath applies one of the four logical operators, qubit by
qubit. The energy for this comes from a register in the bath, which is filled by the coupling to
pinned spins. Three details of the bath are chosen differently:

* Every step of the clock acts on the spins with a traceless Pauli operator. Where a step of the
  note leaves the spins unchanged, this is the Pauli matrix `Z` on a pinned spin. So the partial
  traces of the `V_i` over the spins vanish, and `H_B` is diagonal. The note moves the partial
  traces of the hopping terms into `H_B`.
* The register takes its values in a cyclic group. The values that are not allowed at a position
  of the clock have a large energy, while the note removes them from the space of the bath.
* After `j` ramp steps the register is allowed to lie between `δj/2 − 1` and `δj`, for every `j`.
  The note uses the lower end `−δj` for `j ≤ k` and `δj/2` for `j > k`.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain `leanprover/lean4:v4.35.0`
is pinned in `lean-toolchain`. Mathlib `v4.35.0` and `passive-quantum-memory` are pinned in
`lakefile.toml` and `lake-manifest.json`.

```bash
lake exe cache get                    # download prebuilt Mathlib
lake build                            # build and check everything
lake env lean scripts/Axioms.lean     # print the axioms of the four theorems
lake env lean scripts/AllShifts.lean  # check the theorems for all shifts, see remark 2
```

The first `lake build` also compiles `passive-quantum-memory`. It took twelve minutes on a machine
with eight cores.

## Layout

To check the statements of the theorems, it is enough to read the following definitions, together
with the ones that these files take from `passive-quantum-memory`:

* for all theorems: `Memory.lean`, `Decoder.lean`, the definitions in `HaydenCleaners.lean`,
  `Bath.lean` and `Channel.lean`;
* for Theorem 2 also `LowEnergy.lean`;
* for Theorem 3 also `Fields.lean` and the definitions `Chain`, `PauliChain` and `pauli` in
  `Labels.lean`;
* for Theorem 4 also `ProductState.lean`.

The theorems are at the end of `Main.lean`, `BandObservables.lean`, `Oscillators.lean` and
`ProductFailure.lean`. All files are in `SharedBath/`.

| Files | Content |
|---|---|
| **Definitions** | |
| `Memory` | parameters, spin space, checks, `H₀`, decoded observables, factorizations `A ⊗ G` |
| `Decoder` | the recursive parity functions of the decoder, with the local cleaners as a parameter |
| `HaydenCleaners` | the explicit rule for the local cleaners, and the proof that it is valid |
| `Bath` | couplings to the bath, the Hamiltonian `H`, Gibbs states, time evolution |
| `Channel` | the storage channel, the trace norm, the diamond norm |
| `LowEnergy` | ordered eigenvalues and eigenvectors, the projection onto the two lowest eigenstates |
| `Fields` | harmonic modes, couplings with fields, the Hamiltonian with modes, its storage channel |
| `ProductState` | the channel of the experiment that starts from a product of thermal states |
| **Theorem 1** | |
| `Checks`, `AnticommutingPair`, `DecodedObservables` | the checks are commuting projections; the algebra of `X_dec` and `Z_dec`; the encoded qubit exists |
| `Syndrome` | syndrome distributions that satisfy the window bound, the gauge bound, the abstract hopping model |
| `Labels`, `Lattice` | Pauli operators on the lattice, the checks they flip, their commutation signs |
| `CouplingPauli`, `CouplingAverage`, `CouplingChecks`, `CouplingModel` | step 1, the Pauli decomposition of the `V_i` |
| `WindowNorms`, `WindowPeierls`, `WindowModel`, `WindowBlock`, `WindowRecursion`, `WindowGauge`, `Window` | step 2, the window bound |
| `CleanerSpec`, `CleanerContraction`, `CleanerLocal`, `CleanerCluster`, `CleanerWitness` | properties of the decoder for arbitrary valid cleaners: contraction of the syndrome and locality |
| `Tower`, `TowerStep`, `TowerGood`, `TowerBase`, `TowerLocalGeometry`, `TowerLocal` | the graph of the checks at all levels of the decoder, and its local recovery chains |
| `GaugeGeometry`, `GaugeSum`, `GaugeRecovery`, `Gauge` | step 3, the gauge bound |
| `Percolation`, `RareEvent` | step 4, the probability of a decoding failure |
| `HilbertSchmidt`, `Diagonalization`, `Gibbs`, `Evolution`, `TraceNorm`, `Readout`, `PauliTransfer`, `Diamond` | Gibbs states up to `β = ∞`, time evolution, and the diamond norm bound from commutators |
| `Storage`, `Main` | step 5, and Theorem 1 |
| **Theorem 2** | |
| `BulkGapSpectrum`, `BulkGapGroundSpace`, `BulkGapPerturbation`, `BulkGapBand`, `BulkGap` | the gap above the two lowest eigenvalues |
| `LowBand`, `BandObservables` | from second moments to the two lowest eigenstates, and Theorem 2 |
| **Theorem 3** | |
| `FieldModel`, `Cutoff` | syndrome models coupled to modes with finitely many levels; the cutoff |
| `FieldWord`, `FieldWordNorms`, `FieldLadder`, `FieldExchange` | words of heat kernels, and the exchange of lowering and raising operators with them |
| `FieldWindowSlot`, `FieldWindowStep`, `FieldWindowRecursion`, `FieldWindow` | the window bound for words |
| `FieldWeight`, `FieldTerm`, `FieldComparison` | the comparison of partition functions |
| `FieldMomentsExchange`, `FieldMomentsWord`, `FieldMoments` | second moments of the commutators |
| `FieldCouplingModel`, `FieldStorage` | the contacts as a syndrome model, and the storage bound with a cutoff |
| `CutoffForm`, `CutoffVectors`, `CutoffBounds` | bounds for the Hamiltonian that are uniform in the cutoff |
| `CutoffOperator`, `CutoffStrong`, `CutoffTrace`, `CutoffRead`, `CutoffLimit` | convergence of the channels with a cutoff |
| `CompactResolvent`, `DiagonalPerturbation`, `FieldOperators`, `FieldSpectrum` | the Hamiltonian with modes is self-adjoint and has an orthonormal basis of eigenvectors |
| `FieldChannel`, `FieldEigenbasis` | the channel as an expectation in the Gibbs state, its limit at zero temperature, and its independence of the eigenbasis |
| `Oscillators` | Theorem 3 |
| **Theorem 4** | |
| `ClockModel`, `ClockPins`, `ClockParameters` | the bath with a clock, and its parameters |
| `PerfectTransfer`, `ClockTransfer`, `ClockPath`, `ClockDynamics` | the clock moves from the first to the second idle interval and applies a logical operator |
| `ClockCouplingSupport`, `ClockCouplingStep`, `ClockCoupling` | the terms `V_i` have bounded range and incidence, and their partial traces vanish |
| `ClockWeights` | the weights of the initial states of the clock and of the typical syndromes |
| `DepolarizationNorm`, `DepolarizationTwirl`, `Depolarization` | four logical operators with equal weight erase the qubit |
| `ProductFailure` | Theorem 4 |

## Adapted files

`Decoder.lean`, the five files `Cleaner*.lean` and one proof in `HaydenCleaners.lean` are adapted
from `passive-quantum-memory`, which is under the Apache License 2.0. The header of each file names
the original files and the changes. The licence is in
[`third_party/passive-quantum-memory/LICENSE`](third_party/passive-quantum-memory/LICENSE).
