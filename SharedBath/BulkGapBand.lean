import SharedBath.BulkGapGroundSpace
import SharedBath.BulkGapPerturbation
import Proofs.TwoAxisMemorySynthesis.Part1TwoAxisMemorySynthesis

/-!
# The low-energy band of the perturbed memory

The stability theorem of the memory provides, for all sufficiently large levels and all
sufficiently weak quasi-local perturbations `V`, a unitary `U` such that the quadratic form of
`U⋆ (H₀ + V) U` differs from that of `H₀ + E` by at most a quarter of the form of `H₀` plus a
small multiple of the identity. The image under `U` of the ground space of `H₀` is therefore a
two-dimensional trial space on which the form of `H₀ + V` is close to `E`, and the form is
larger by almost `3/4` on its orthogonal complement. This gives a two-dimensional subspace on
which the form is at most some number `E'`, while it is at least `E' + 1/2` on the orthogonal
complement. The strength of the perturbation and the level that are needed depend only on the
range `R` of the perturbation.
-/

noncomputable section

open scoped Matrix ComplexOrder InnerProductSpace InnerProduct
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace SharedBath

namespace BulkGapBand

open BulkGapGroundSpace BulkGapPerturbation

/-- The quasi-local perturbations of the memory at level `k`. -/
abbrev Perturbation (k : ℕ) : Type :=
  QuasiLocalPerturbation 3 (bdlBoxSide k) (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL))

/-- The quadratic form of `H₀ + V`, conjugated by a unitary and compared with `H₀ + E`. -/
lemma re_inner_conj_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (U : unitary (F →L[ℂ] F)) (H K : F →L[ℂ] F) (E : ℝ) (ψ : F) :
    RCLike.re (inner ℂ ψ ((U.1† * H * U.1 - K - (E : ℂ) • 1) ψ)) =
      RCLike.re (inner ℂ (unitaryToLinearIsometryEquiv U ψ)
        (H (unitaryToLinearIsometryEquiv U ψ))) -
        RCLike.re (inner ℂ ψ (K ψ)) - E * ‖ψ‖ ^ 2 := by
  have h1 : unitaryToLinearIsometryEquiv U ψ = U.1 ψ := rfl
  rw [sub_apply, sub_apply, inner_sub_right, inner_sub_right, map_sub, map_sub,
    re_inner_smul_one, h1, inner_unitary_conj U H ψ]

/-- A unitary conjugation that brings `H₀ + V` close to `H₀ + E` in the sense of quadratic forms
gives a subspace of the dimension of the ground space on which the form of `H₀ + V` is small,
while it is larger by at least `1/2` on the orthogonal complement. -/
lemma exists_subspace_of_form_bound {D L : ℕ} {S : BoxD D L → Type} [∀ x, Fintype (S x)]
    [∀ x, DecidableEq (S x)] {ι : Type} [Fintype ι] [DecidableEq ι]
    (sys : IndexedCommutingProjectorHamiltonian D L S ι) (V : QuasiLocalPerturbation D L S)
    (hw : ∀ i, 1 ≤ sys.weight i)
    (U : unitary (ManyBodyHilbertSpace S →L[ℂ] ManyBodyHilbertSpace S)) (E δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hform : ∀ ψ, |RCLike.re (inner ℂ ψ ((U.1† * (sys.H0 + V.totalPerturbation) * U.1 - sys.H0 -
      (E : ℂ) • 1) ψ))| ≤ bhmSandwichDeviation * RCLike.re (inner ℂ ψ (sys.H0 ψ)) +
        (δ / 4) * ‖ψ‖ ^ 2) :
    ∃ (W : Submodule ℂ (ManyBodyHilbertSpace S)) (E' : ℝ),
      Module.finrank ℂ W = sys.groundDegeneracy ∧
      (∀ ψ ∈ W, RCLike.re (inner ℂ ψ ((sys.H0 + V.totalPerturbation) ψ)) ≤ E' * ‖ψ‖ ^ 2) ∧
      ∀ ψ ∈ Wᗮ, (E' + 1 / 2) * ‖ψ‖ ^ 2 ≤
        RCLike.re (inner ℂ ψ ((sys.H0 + V.totalPerturbation) ψ)) := by
  have hband := indexedHasStableLowEnergyBand_of_singleDressedBound_main sys V hw (1 / 16)
    (unitaryToLinearIsometryEquiv U) E (1 / 4) (δ / 4) le_rfl (by linarith) (by linarith)
    fun ϕ => by
      rw [← re_inner_conj_sub]
      exact hform ϕ
  obtain ⟨-, W, E', hW, -, hlow, hhigh, -, -⟩ := hband
  exact ⟨W, E' + 1 / 16, hW, fun ψ hψ => (hlow ψ hψ).2, fun ψ hψ => hhigh ψ hψ⟩

/-- The dressing bundle of the memory at any side `L` gives such a subspace. -/
lemma exists_subspace_of_bundle {L : ℕ} [NeZero L]
    (m : InhomogeneousMemoryChallenge.Inhomogeneous3DMemoryRealization L qCodeBDL r0BDL mMaxBDL
      cStarBDL (collarConstRCABDL : ℝ) betaCritBDL cFBDL etaBDL cMemBDL)
    (V : QuasiLocalPerturbation 3 L (UniformSite3D L (CodeSlotConfig qCodeBDL))) (δ : ℝ)
    (g : ℕ → ℝ) (hδ : δ ≤ 1 / 8) (h : HasZeroTempDressingBundle m V δ g) :
    ∃ (W : Submodule ℂ (ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig qCodeBDL))))
      (E : ℝ), Module.finrank ℂ W = m.sys.groundDegeneracy ∧
      (∀ ψ ∈ W, RCLike.re (inner ℂ ψ ((m.sys.H0 + V.totalPerturbation) ψ)) ≤ E * ‖ψ‖ ^ 2) ∧
      ∀ ψ ∈ Wᗮ, (E + 1 / 2) * ‖ψ‖ ^ 2 ≤
        RCLike.re (inner ℂ ψ ((m.sys.H0 + V.totalPerturbation) ψ)) := by
  obtain ⟨U, E, -, -, hform, -⟩ := h
  exact exists_subspace_of_form_bound m.sys V m.sys.weight_ge_one U E δ hδ hform

seal bdlBoxSide in
/-- **The low-energy band.** For weak perturbations of range `R` at a sufficiently large level
there is a two-dimensional subspace on which the quadratic form of `H₀ + V` is at most `E`,
while it is at least `E + 1/2` on the orthogonal complement. -/
theorem exists_band (R : ℕ) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ J : ℝ, 0 ≤ J → J ≤ J₀ →
      ∀ V : Perturbation k, V.SatisfiesDecayBound J (cutoff R) →
        ∃ (W : Submodule ℂ (ManyBodyHilbertSpace
            (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL)))) (E : ℝ),
          Module.finrank ℂ W = 2 ∧
          (∀ ψ ∈ W, RCLike.re (inner ℂ ψ (((bdlInhomogeneousSystem k).H0 +
            V.totalPerturbation) ψ)) ≤ E * ‖ψ‖ ^ 2) ∧
          ∀ ψ ∈ Wᗮ, (E + 1 / 2) * ‖ψ‖ ^ 2 ≤ RCLike.re (inner ℂ ψ
            (((bdlInhomogeneousSystem k).H0 + V.totalPerturbation) ψ)) := by
  obtain ⟨J₀, k₀, δ, g, hJ₀, hδ, -, h⟩ :=
    bdl_inhomogeneous_zero_temp_dressing_bundle_exists Part1TwoAxisMemorySynthesis.memBDL
      (fun k => ⟨(Part1TwoAxisMemorySynthesis.memBDL_spec k).2.2.1,
        (Part1TwoAxisMemorySynthesis.memBDL_spec k).2.2.2.1⟩)
      (cutoff R) (isSuperpolynomialDecay_cutoff R)
  obtain ⟨k₁, hk₁⟩ := exists_k_eight_of_isSuperpolynomialDecay hδ
  refine ⟨J₀, hJ₀, max k₀ k₁, fun k hk J hJ hJJ V hV => ?_⟩
  have h1 := exists_subspace_of_bundle (Part1TwoAxisMemorySynthesis.memBDL k) V
    (δ (bdlBoxSide k)) g (hk₁ k ((le_max_right _ _).trans hk)).1
    (h k ((le_max_left _ _).trans hk) J hJ hJJ V hV)
  rw [(Part1TwoAxisMemorySynthesis.memBDL_spec k).1, groundDegeneracy_eq_two] at h1
  exact h1

end BulkGapBand

end SharedBath
