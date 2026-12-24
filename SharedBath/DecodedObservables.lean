import SharedBath.Labels
import SharedBath.AnticommutingPair

/-!
# The decoded observables and the encoded qubit

This file proves the algebraic properties of the two decoded observables `Zdec` and `Xdec`.

* They are the bare logical Pauli operators, multiplied by a sign for each syndrome
  (`Xdec_eq_sum`, `Zdec_eq_sum`).
* They are Hermitian, square to `1`, anticommute, and commute with the projection onto each
  syndrome (`Xdec_isHermitian`, `Xdec_mul_self`, `Xdec_mul_Zdec`, `Xdec_mul_Psyn`, and the same for
  `Zdec`).
* The spin space has a factorization `ℂ² ⊗ G` in which `Zdec` and `Xdec` are the Pauli matrices of
  the first factor (`exists_logicalFactorization`). In each such factorization all checks act on `G`
  only (`LogicalFactorization.exists_check`).

The bare logical operators commute with all checks, because their chains have zero syndrome, and
they anticommute with each other, because their chains overlap in an odd number of slots. Both facts
are part of Hayden's formalization of the memory. An operator that commutes with all checks also
commutes with each sum `∑ s, ± P_s` over the syndromes, and such a sum is a self-adjoint operator
with square `1`. The properties of `Zdec` and `Xdec` follow from this.

All identities between operators are proved for a lattice of arbitrary side `L` with an arbitrary
number `q` of slots at each site. They are specialized to the side `Λ ^ (2k+4)` in the form of
identities between matrices. This matters for the type checker, which must never evaluate the side.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace DecodedObservables

/-! ## Operators with a sign for each syndrome -/

section SignedOperators

variable {D L : ℕ} {Site : BoxD D L → Type} [∀ x, Fintype (Site x)] [∀ x, DecidableEq (Site x)]
  {ι : Type} [Fintype ι] [DecidableEq ι] (sys : IndexedCommutingProjectorHamiltonian D L Site ι)
  {A B : ManyBodyHilbertSpace Site →L[ℂ] ManyBodyHilbertSpace Site}

/-- An operator that commutes with all checks commutes with each sum `∑ s, ± P_s`. -/
theorem commute_syndromeSignOp (hA : ∀ i, Commute (sys.checkProj i) A)
    (sgn : (ι → Bool) → ZMod 2) : Commute A (syndromeSignOp sys sgn) := by
  refine Commute.sum_right _ _ _ fun s _ => ?_
  rw [commute_iff_eq, clm_mul_smul, clm_smul_mul,
    (commute_syndromeProjector_of_commute_checkProj sys (fun i => (hA i).symm) s).eq]

/-- If `A` is self-adjoint and commutes with all checks, then `A ∑ s, ± P_s` is self-adjoint. -/
theorem isSelfAdjoint_mul_syndromeSignOp (hA : ∀ i, Commute (sys.checkProj i) A)
    (hA' : IsSelfAdjoint A) (sgn : (ι → Bool) → ZMod 2) :
    IsSelfAdjoint (A * syndromeSignOp sys sgn) :=
  (hA'.commute_iff (syndromeSignOp_props sys sgn).1).mp (commute_syndromeSignOp sys hA sgn)

/-- If `A² = 1` and `A` commutes with all checks, then `(A ∑ s, ± P_s)² = 1`. -/
theorem mul_syndromeSignOp_mul_self (hA : ∀ i, Commute (sys.checkProj i) A) (hA' : A * A = 1)
    (sgn : (ι → Bool) → ZMod 2) :
    A * syndromeSignOp sys sgn * (A * syndromeSignOp sys sgn) = 1 := by
  rw [(commute_syndromeSignOp sys hA sgn).symm.mul_mul_mul_comm, hA',
    (syndromeSignOp_props sys sgn).2.1, one_mul]

/-- If `A` commutes with all checks, then so does `A ∑ s, ± P_s`. -/
theorem mul_syndromeSignOp_commute_checkProj (hA : ∀ i, Commute (sys.checkProj i) A)
    (sgn : (ι → Bool) → ZMod 2) (i : ι) :
    Commute (A * syndromeSignOp sys sgn) (sys.checkProj i) :=
  (hA i).symm.mul_left ((syndromeSignOp_props sys sgn).2.2.1 i).symm

/-- If `A` and `B` anticommute and both commute with all checks, then `A ∑ s, ± P_s` and
`B ∑ s, ± P_s` anticommute, for each choice of the signs. -/
theorem mul_syndromeSignOp_anticommute (hA : ∀ i, Commute (sys.checkProj i) A)
    (hB : ∀ i, Commute (sys.checkProj i) B) (hAB : A * B = -(B * A))
    (sgnA sgnB : (ι → Bool) → ZMod 2) :
    A * syndromeSignOp sys sgnA * (B * syndromeSignOp sys sgnB) =
      -(B * syndromeSignOp sys sgnB * (A * syndromeSignOp sys sgnA)) := by
  have hSS : Commute (syndromeSignOp sys sgnA) (syndromeSignOp sys sgnB) :=
    commute_syndromeSignOp sys (syndromeSignOp_props sys sgnA).2.2.1 sgnB
  rw [(commute_syndromeSignOp sys hB sgnA).symm.mul_mul_mul_comm,
    (commute_syndromeSignOp sys hA sgnB).symm.mul_mul_mul_comm, hAB, hSS.eq]
  exact neg_mul (B * A) _

end SignedOperators

/-! ## Decoded observables on a lattice of arbitrary side -/

section Generic

variable {L q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (sys : IndexedCommutingProjectorHamiltonian 3 L (UniformSite3D L (CodeSlotConfig q)) ι)
  {A : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
    ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))}

/-- The matrix, in the computational basis, of an operator on the spins of a lattice of side `L`
with `q` slots at each site. For the memory this is `mat`. -/
def matL (T : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))) :
    Matrix (Box3D L → CodeSlotConfig q) (Box3D L → CodeSlotConfig q) ℂ :=
  Matrix.toEuclideanCLM (n := Box3D L → CodeSlotConfig q) (𝕜 := ℂ) |>.symm T

/-- The matrix of `A ∑ s, ± P_s`. For the memory, `Xdec` and `Zdec` have this form. -/
def decL (A : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))) (sgn : (ι → Bool) → ZMod 2) :
    Matrix (Box3D L → CodeSlotConfig q) (Box3D L → CodeSlotConfig q) ℂ :=
  matL A * ∑ s : ι → Bool, signScalar (sgn s) • matL (sys.syndromeProjector s)

theorem matL_mul (S T : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))) :
    matL (S * T) = matL S * matL T := map_mul _ S T

theorem matL_one : matL (L := L) (q := q) 1 = 1 := map_one _

/-- The matrices of commuting operators commute. -/
theorem matL_mul_comm {S T : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))} (h : Commute S T) :
    matL S * matL T = matL T * matL S := by
  rw [← matL_mul, h.eq, matL_mul]

/-- A decoded observable is the matrix of a single operator. -/
theorem decL_eq_matL (A : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))) (sgn : (ι → Bool) → ZMod 2) :
    decL sys A sgn = matL (A * syndromeSignOp sys sgn) := by
  rw [matL_mul, decL, syndromeSignOp]
  congr 1
  exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => map_smul _ _ _)).symm

/-- A decoded observable formed from a self-adjoint operator is Hermitian. -/
theorem decL_isHermitian (hA : ∀ i, Commute (sys.checkProj i) A) (hA' : IsSelfAdjoint A)
    (sgn : (ι → Bool) → ZMod 2) : (decL sys A sgn).IsHermitian := by
  rw [decL_eq_matL]
  exact (map_star _ _).symm.trans
    (congrArg matL (isSelfAdjoint_mul_syndromeSignOp sys hA hA' sgn))

/-- A decoded observable formed from an operator with square `1` has square `1`. -/
theorem decL_mul_self (hA : ∀ i, Commute (sys.checkProj i) A) (hA' : A * A = 1)
    (sgn : (ι → Bool) → ZMod 2) : decL sys A sgn * decL sys A sgn = 1 := by
  rw [decL_eq_matL, ← matL_mul, mul_syndromeSignOp_mul_self sys hA hA' sgn, matL_one]

/-- A decoded observable commutes with all checks. -/
theorem decL_mul_checkProj (hA : ∀ i, Commute (sys.checkProj i) A) (sgn : (ι → Bool) → ZMod 2)
    (i : ι) :
    decL sys A sgn * matL (sys.checkProj i) = matL (sys.checkProj i) * decL sys A sgn := by
  rw [decL_eq_matL]
  exact matL_mul_comm (mul_syndromeSignOp_commute_checkProj sys hA sgn i)

/-- A decoded observable commutes with the projection onto each syndrome. -/
theorem decL_mul_syndromeProjector (hA : ∀ i, Commute (sys.checkProj i) A)
    (sgn : (ι → Bool) → ZMod 2) (s : ι → Bool) :
    decL sys A sgn * matL (sys.syndromeProjector s) =
      matL (sys.syndromeProjector s) * decL sys A sgn := by
  rw [decL_eq_matL]
  exact matL_mul_comm (commute_syndromeProjector_of_commute_checkProj sys
    (mul_syndromeSignOp_commute_checkProj sys hA sgn) s)

/-- If the chains `a` and `c` overlap in an odd number of slots, and `X(c)` and `Z(a)` commute with
all checks, then the decoded observables formed from `X(c)` and `Z(a)` anticommute. -/
theorem decL_anticommute {a c : BoxSlot3D L q → ZMod 2}
    (hX : ∀ i, Commute (sys.checkProj i) (weylPauliX c))
    (hZ : ∀ i, Commute (sys.checkProj i) (weylPauliZ a)) (hac : ∑ p, a p * c p = 1)
    (sgnX sgnZ : (ι → Bool) → ZMod 2) :
    decL sys (weylPauliX c) sgnX * decL sys (weylPauliZ a) sgnZ =
      -(decL sys (weylPauliZ a) sgnZ * decL sys (weylPauliX c) sgnX) := by
  rw [decL_eq_matL, decL_eq_matL, ← matL_mul, ← matL_mul,
    mul_syndromeSignOp_anticommute sys hX hZ
      (weylPauliX_anticomm_weylPauliZ_of_symplectic_one a c hac) sgnX sgnZ]
  exact map_neg _ _

theorem matL_weylPauliX_mul_zero (c : BoxSlot3D L q → ZMod 2) :
    matL (weylPauliX c) * matL (weylPauliZ 0) = matL (weylPauliX c) := by
  rw [weylPauliZ_zero, matL_one, mul_one]

theorem matL_weylPauliX_zero_mul (a : BoxSlot3D L q → ZMod 2) :
    matL (weylPauliX 0) * matL (weylPauliZ a) = matL (weylPauliZ a) := by
  rw [weylPauliX_zero, matL_one, one_mul]

end Generic

/-! ## Syndromes as sets of violated checks -/

/-- A function to `Bool` is the same as the set of points at which it is true. -/
theorem bijective_decide_mem (α : Type) [Fintype α] [DecidableEq α] :
    Function.Bijective fun (s : Finset α) (a : α) => decide (a ∈ s) := by
  refine ⟨fun s t h => ?_, fun s => ⟨Finset.univ.filter fun a => s a = true, ?_⟩⟩
  · ext a
    exact decide_eq_decide.mp (congrFun h a)
  · funext a
    simp

/-- A sum over all functions to `Bool` is a sum over all finite sets. -/
theorem sum_bool_eq_sum_finset {α M : Type} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (f : (α → Bool) → M) :
    ∑ s : α → Bool, f s = ∑ s : Finset α, f fun a => decide (a ∈ s) :=
  ((bijective_decide_mem α).sum_comp f).symm

/-- The real sign `(-1)^a` and the complex sign `signScalar a` agree. -/
theorem ofReal_sign (a : ZMod 2) : ((if a = 0 then 1 else -1 : ℝ) : ℂ) = signScalar a := by
  unfold signScalar
  split_ifs <;> simp

/-! ## The decoded observables of the memory -/

/-- The observable `Xdec` is an instance of the general construction `decL`. -/
theorem Xdec_eq_decL (K : LocalCleaners) (k : ℕ) :
    Xdec K k = decL (bdlInhomogeneousSystem k) (weylPauliX (bdlPushChain k (bdlWeldedLX k)))
      fun s => psiX K k (bdlPullSynX k s) := rfl

/-- The observable `Zdec` is an instance of the general construction `decL`. -/
theorem Zdec_eq_decL (K : LocalCleaners) (k : ℕ) :
    Zdec K k = decL (bdlInhomogeneousSystem k) (weylPauliZ (bdlPushChain k (bdlWeldedLZ k)))
      fun s => psiZ K k (bdlPullSynZ k s) := rfl

/-- The observable `Xdec` commutes with all checks. -/
theorem Xdec_mul_Q (K : LocalCleaners) (k : ℕ) (j : Check k) :
    Xdec K k * Q k j = Q k j * Xdec K k :=
  decL_mul_checkProj _ (weylPauliX_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLX k)) _ j

/-- The observable `Zdec` commutes with all checks. -/
theorem Zdec_mul_Q (K : LocalCleaners) (k : ℕ) (j : Check k) :
    Zdec K k * Q k j = Q k j * Zdec K k :=
  decL_mul_checkProj _ (weylPauliZ_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLZ k)) _ j

end DecodedObservables

open DecodedObservables

/-! ## Algebraic properties of the decoded observables -/

/-- The observable `Xdec` is the bare logical operator `X̄`, multiplied by the sign of the decoder
for each set of violated checks. -/
theorem Xdec_eq_sum (K : LocalCleaners) (k : ℕ) :
    Xdec K k = pauli (logicalX k) *
      ∑ s : Finset (Check k), (signX k s : ℂ) • Psyn k (boolSyndrome s) := by
  have h1 : pauli (logicalX k) = Xbar k := matL_weylPauliX_mul_zero _
  rw [h1, Xdec, sum_bool_eq_sum_finset]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => congrArg (· • _) (ofReal_sign _).symm)

/-- The observable `Zdec` is the bare logical operator `Z̄`, multiplied by the sign of the decoder
for each set of violated checks. -/
theorem Zdec_eq_sum (K : LocalCleaners) (k : ℕ) :
    Zdec K k = pauli (logicalZ k) *
      ∑ s : Finset (Check k), (signZ k s : ℂ) • Psyn k (boolSyndrome s) := by
  have h1 : pauli (logicalZ k) = Zbar k := matL_weylPauliX_zero_mul _
  rw [h1, Zdec, sum_bool_eq_sum_finset]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => congrArg (· • _) (ofReal_sign _).symm)

/-- The observable `Xdec` is Hermitian. -/
theorem Xdec_isHermitian (K : LocalCleaners) (k : ℕ) : (Xdec K k).IsHermitian :=
  decL_isHermitian _ (weylPauliX_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLX k))
    (weylPauliX_isSelfAdjoint _) _

/-- The observable `Zdec` is Hermitian. -/
theorem Zdec_isHermitian (K : LocalCleaners) (k : ℕ) : (Zdec K k).IsHermitian :=
  decL_isHermitian _ (weylPauliZ_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLZ k))
    (weylPauliZ_isSelfAdjoint _) _

/-- The observable `Xdec` has square `1`. -/
theorem Xdec_mul_self (K : LocalCleaners) (k : ℕ) : Xdec K k * Xdec K k = 1 :=
  decL_mul_self _ (weylPauliX_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLX k))
    (weylPauliX_sq_eq_one _) _

/-- The observable `Zdec` has square `1`. -/
theorem Zdec_mul_self (K : LocalCleaners) (k : ℕ) : Zdec K k * Zdec K k = 1 :=
  decL_mul_self _ (weylPauliZ_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLZ k))
    (weylPauliZ_sq_eq_one _) _

/-- The two decoded observables anticommute. -/
theorem Xdec_mul_Zdec (K : LocalCleaners) (k : ℕ) : Xdec K k * Zdec K k = -(Zdec K k * Xdec K k) :=
  decL_anticommute _ (weylPauliX_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLX k))
    (weylPauliZ_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLZ k))
    ((sum_bdlPushChain_mul_bdlPushChain_eq_dualPairing k _ _).trans
      (dualPairing_bdlWeldedLZ_bdlWeldedLX k)) _ _

/-- The observable `Xdec` commutes with the projection onto each syndrome. -/
theorem Xdec_mul_Psyn (K : LocalCleaners) (k : ℕ) (s : Syndrome k) :
    Xdec K k * Psyn k s = Psyn k s * Xdec K k :=
  decL_mul_syndromeProjector _
    (weylPauliX_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLX k)) _ s

/-- The observable `Zdec` commutes with the projection onto each syndrome. -/
theorem Zdec_mul_Psyn (K : LocalCleaners) (k : ℕ) (s : Syndrome k) :
    Zdec K k * Psyn k s = Psyn k s * Zdec K k :=
  decL_mul_syndromeProjector _
    (weylPauliZ_bdlPushChain_commute_checkProj k _ (syndrome_bdlWeldedLZ k)) _ s

/-! ## The encoded qubit -/

/-- The spin space has a factorization `ℂ² ⊗ G` in which the decoded observables are the Pauli
matrices of the first factor. -/
theorem exists_logicalFactorization (K : LocalCleaners) (k : ℕ) :
    ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G), Nonempty (LogicalFactorization K k G) := by
  obtain ⟨G, hG, hG', W, h1, h2, h3, h4⟩ := AnticommutingPair.exists_unitary (Xdec_isHermitian K k)
    (Zdec_isHermitian K k) (Xdec_mul_self K k) (Zdec_mul_self K k) (Xdec_mul_Zdec K k)
  exact ⟨G, hG, hG', ⟨⟨W, h1, h2, h3, h4⟩⟩⟩

/-- In each factorization `ℂ² ⊗ G` in which the decoded observables are the Pauli matrices of the
first factor, all checks act on `G` only. -/
theorem LogicalFactorization.exists_check {K : LocalCleaners} {k : ℕ} {G : Type} [Fintype G]
    [DecidableEq G] (fac : LogicalFactorization K k G) (j : Check k) :
    ∃ q : Matrix G G ℂ, fac.Wᴴ * Q k j * fac.W = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ q := by
  apply AnticommutingPair.exists_eq_one_kronecker
  · rw [← fac.Zdec_eq]
    exact AnticommutingPair.conj_mul_conj_comm fac.coisometry (Zdec_mul_Q K k j).symm
  · rw [← fac.Xdec_eq]
    exact AnticommutingPair.conj_mul_conj_comm fac.coisometry (Xdec_mul_Q K k j).symm

end SharedBath
