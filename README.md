# Uniform storage with a shared bath: a Lean 4 formalization

This repository is a Lean 4 + Mathlib formalization of Theorem 1 ("Uniform storage with a shared
bath") of the note *Low-temperature stability of a three-dimensional passive quantum memory in a
shared bath*, curated by Paata Ivanisvili (December 2026). The note concerns Patrick Hayden's
three-dimensional passive quantum memory.

* **Main theorem:** `SharedBath.uniform_storage` in [`SharedBath/Main.lean`](SharedBath/Main.lean).
  It states all of Theorem 1, including the sentence about `|t| ≤ e^{4w}`.
* **Axioms:** `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean.
  The sources declare no axioms and contain no `sorry`, `admit`, `native_decide`, `implemented_by`
  or `extern`.
* **Scope:** only Theorem 1 is formalized. The other results of the note (the low-energy band,
  oscillator fields, the failure for a product of thermal states, dissipative dynamics) are not.

## The theorem

Theorem 1 of the note:

> There are constants `J_* > 0`, `C < ∞` and `k₀` depending only on `R, d₀` and the code
> construction such that if `k ≥ k₀` and `max_i ‖V_i‖ ≤ J_*`, then
>
> `‖N_t − id‖_⋄ ≤ min{2, C N |t| e^{−11w}}` for `750 ≤ β ≤ ∞`.
>
> In particular, the error is at most `e^{−2w}` for `|t| ≤ e^{4w}` and all sufficiently large `k`.
> The constants are independent of the dimension and spectrum of the bath.

The Lean statement:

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

### The theorem, clause by clause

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

### The objects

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
   `Classical.choose`, and the main theorem is about the code with these shifts. The script
   `scripts/AllShifts.lean` checks that the theorem holds for all shifts with these bounds. It lists
   the bounds.
3. *The decoder.* The parity functions use local cleaners: chains that remove the violated checks on
   one cylinder or one star of the code. In `Decoder.lean` the cleaners are a parameter `K`. The
   main theorem is about `haydenCleaners`, the explicit rule of [H, Lemmas 4.1 and 4.2]. The rule
   compares three candidates on a cylinder and two on a star. It takes the one with the smallest
   export to the neighbours, counted as in [H], and in a tie the first one. [H] leaves two details
   of the rule open, the base point on the rim of a cylinder and the canonical corner segments. The
   Lean definition fixes them, where necessary by `Classical.choose`. The theorem
   `uniform_storage_of_cleaners` is Theorem 1 for all cleaners with the syndrome and the export
   bound that the two lemmas state, so it covers every choice of these details.

   Hayden's formalization takes some cleaners with these properties by `Classical.choose`. For this
   reason the decoder is defined in this repository. Except for the cleaners, the definitions are
   the ones of his formalization.
4. *Cubes.* `boxCube x l` is the set of the sites `y` with `x_μ ≤ y_μ < x_μ + l` for `μ = 1, 2, 3`.
   The corner `x` is a site of the lattice, the side `l` is between `1` and `R` and counts sites,
   and the cube is cut off at the boundary of the lattice. Another convention changes only the
   values of `R` and `d₀`.
5. *The channel.* `swapEvolveRead F U ρ` is the map `τ ↦ Tr_C [U (τ ⊗ Tr_A ρ) U†]`, where the
   unitary `F` identifies `A ⊗ C` with the total space and `C = G ⊗ B`.

These theorems confirm that the definitions mean what they should:

| Lean theorem | Statement |
|---|---|
| `Q_eq`, `Q_mul_comm` | each check is `0` or `(1 − S)/2` with `S` a product of Pauli matrices `X` or of Pauli matrices `Z`, and the checks commute |
| `Q_mul_Psyn`, `Psyn_mul_Psyn`, `sum_Psyn`, `H0_mul_Psyn` | the `P_s^syn` are the joint spectral projections of the checks, and `H₀` counts the violated checks |
| `cylinderRule_valid`, `starRule_valid` | the cleaners of the explicit rule have the syndrome and the export bound that [H, Lemmas 4.1 and 4.2(i)] state |
| `existsUnique_isCylinderBase`, `existsUnique_isStarBase` | in each step of the construction, each local syndrome of a chain has exactly one chain from which the rule starts, so the rule determines the cleaners once the two details of remark 3 are fixed |
| `uniform_storage_of_cleaners` | Theorem 1 for all cleaners with this syndrome and this bound |
| `exists_logicalFactorization` | for every `k` there is a factorization `H_spin = A ⊗ G` as above |
| `LogicalFactorization.exists_check` | in every such factorization, each check has the form `1 ⊗ q` and so acts on `G` |
| `Zdec_isHermitian`, `Zdec_mul_self`, `Xdec_isHermitian`, `Xdec_mul_self`, `Xdec_mul_Zdec` | `Z_dec` and `X_dec` are self-adjoint unitaries that anticommute |
| `gibbs_posSemidef`, `trace_gibbs` | `gibbs H β` is a density matrix for every `0 ≤ β ≤ ∞` |
| `tendsto_gibbs_top` | the state at `β = ∞` is the limit of the Gibbs states as `β → ∞` |
| `isLUB_diamondNorm` | the set in the definition of `diamondNorm` is bounded, so its `sSup` is the least upper bound |

## The proof

The statement is the note's. The proof follows the note's plan, but two of its steps are carried out
differently. Neither change affects the statement.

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

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain `leanprover/lean4:v4.35.0`
is pinned in `lean-toolchain`. Mathlib `v4.35.0` and `passive-quantum-memory` are pinned in
`lakefile.toml` and `lake-manifest.json`.

```bash
lake exe cache get                    # download prebuilt Mathlib
lake build                            # build and check everything
lake env lean scripts/Axioms.lean     # print the axioms of the main theorem
lake env lean scripts/AllShifts.lean  # check the theorem for all shifts, see remark 2
```

The first `lake build` also compiles `passive-quantum-memory`. This took nine minutes on a machine
with eight cores.

## Layout

To check the statement of the theorem, it is enough to read `Memory.lean`, `Decoder.lean`, the
definitions in `HaydenCleaners.lean`, `Bath.lean`, `Channel.lean` and the end of `Main.lean`,
together with the definitions that these files take from `passive-quantum-memory`. All files are in
`SharedBath/`.

| Files | Content |
|---|---|
| `Memory` | parameters, spin space, checks, `H₀`, decoded observables, factorizations `A ⊗ G` |
| `Decoder` | the recursive parity functions of the decoder, with the local cleaners as a parameter |
| `HaydenCleaners` | the explicit rule for the local cleaners, and the proof that it is valid |
| `Bath` | couplings to the bath, the Hamiltonian `H`, Gibbs states, time evolution |
| `Channel` | the storage channel, the trace norm, the diamond norm |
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

## Adapted files

`Decoder.lean`, the five files `Cleaner*.lean` and one proof in `HaydenCleaners.lean` are adapted
from `passive-quantum-memory`, which is under the Apache License 2.0. The header of each file names
the original files and the changes. The licence is in
[`third_party/passive-quantum-memory/LICENSE`](third_party/passive-quantum-memory/LICENSE).
