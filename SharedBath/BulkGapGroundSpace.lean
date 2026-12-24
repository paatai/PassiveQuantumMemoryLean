import SharedBath.Lattice
import Proofs.TwoAxisMemorySynthesis.SiteAlphabetTransport

/-!
# The ground space of the memory is two-dimensional

The ground space of the memory Hamiltonian consists of the vectors fixed by the ground
projection. The amplitude of such a vector vanishes at every spin configuration that violates a
`Z`-check or a pin, and it is invariant under the flips by products of `X`-checks. The welded
code has a single logical qubit: the configurations satisfying all `Z`-checks and all pins form
two orbits under these flips, the orbit of the zero configuration and the orbit of the logical
flip. A ground state is therefore determined by two amplitudes, so the ground space has dimension
at most two. The anticommuting bare logical operators give the reverse inequality.
-/

noncomputable section

open scoped Matrix ComplexOrder InnerProductSpace InnerProduct
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace SharedBath

namespace BulkGapGroundSpace

/-! ## Vectors fixed by a projection that absorbs Pauli operators -/

section Pauli

variable {L q : ℕ}

/-- The amplitudes of a vector fixed by `P` are invariant under the flip `b` when `X(b)` is
absorbed by `P`. -/
lemma apply_flipCodeConfig {b : BoxSlot3D L q → ZMod 2}
    {P : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))}
    (h : weylPauliX b * P = P)
    {v : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))} (hv : P v = v)
    (σ : ManyBodyConfig (UniformSite3D L (CodeSlotConfig q))) :
    v.ofLp (flipCodeConfig b σ) = v.ofLp σ := by
  have h1 : weylPauliX b v = v := by
    have h2 := DFunLike.congr_fun h v
    rwa [mul_apply_eq_comp, hv] at h2
  exact congrFun (congrArg WithLp.ofLp h1) σ

/-- A configuration at which a vector fixed by `P` does not vanish satisfies every parity `a`
such that `Z(a)` is absorbed by `P`. -/
lemma sum_mul_codeConfigBits_eq_zero {a : BoxSlot3D L q → ZMod 2}
    {P : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)) →L[ℂ]
      ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))}
    (h : weylPauliZ a * P = P)
    {v : ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q))} (hv : P v = v)
    {σ : ManyBodyConfig (UniformSite3D L (CodeSlotConfig q))} (hσ : v.ofLp σ ≠ 0) :
    ∑ p, a p * codeConfigBits σ p = 0 := by
  have h1 : weylPauliZ a v = v := by
    have h2 := DFunLike.congr_fun h v
    rwa [mul_apply_eq_comp, hv] at h2
  have h3 : pauliPhase a (codeConfigBits σ) * v.ofLp σ = v.ofLp σ :=
    congrFun (congrArg WithLp.ofLp h1) σ
  by_contra h4
  rw [pauliPhase, ite_eq_right h4, neg_one_mul, neg_eq_iff_add_eq_zero, ← two_mul] at h3
  exact hσ ((mul_eq_zero.mp h3).resolve_left two_ne_zero)

/-- The spin configuration with all bits equal to zero. -/
def zeroConfig (L q : ℕ) : ManyBodyConfig (UniformSite3D L (CodeSlotConfig q)) :=
  fun _ _ => false

/-- Flipping the zero configuration by the bits of `σ` gives `σ`. -/
lemma flipCodeConfig_codeConfigBits (σ : ManyBodyConfig (UniformSite3D L (CodeSlotConfig q))) :
    flipCodeConfig (codeConfigBits σ) (zeroConfig L q) = σ := by
  funext v s
  dsimp only [flipCodeConfig, codeConfigBits, zeroConfig]
  cases σ v s <;> decide

/-- Flips compose additively. -/
lemma flipCodeConfig_add (b c : BoxSlot3D L q → ZMod 2)
    (σ : ManyBodyConfig (UniformSite3D L (CodeSlotConfig q))) :
    flipCodeConfig (b + c) σ = flipCodeConfig b (flipCodeConfig c σ) := by
  funext v s
  dsimp only [flipCodeConfig, Pi.add_apply]
  generalize σ v s = t
  generalize b (v, s) = x
  generalize c (v, s) = y
  revert t x y
  decide

end Pauli

/-! ## Chains on the slots of the lattice -/

section Chains

variable {k : ℕ}

/-- Every slot that carries no pin is the slot of a qubit of the welded code. -/
lemma exists_bdlQubitSiteSlot_eq {v : Site k} {s : Fin qCodeBDL}
    (h : (bdlLocalDescriptor k v).activeSlot s = true) :
    ∃ q, bdlQubitSiteSlot k q = (v, s) := by
  dsimp only [bdlLocalDescriptor, bdlLocalDescriptorOfPlacement] at h
  rw [decide_eq_true_iff] at h
  have h_inj : Function.Injective (bdlCellIndexQ k) :=
    Fin.val_injective.comp (Fintype.equivFin _).injective
  obtain ⟨q, hqv, hqr⟩ :=
    fiber_localRank_surjective_bdl (bdlGridVertexQ k) (bdlCellIndexQ k) h_inj v s.val h
  exact ⟨q, (bdlQubitSiteSlot_eq k q).trans (Prod.ext hqv (Fin.ext hqr))⟩

/-- A chain on the slots that vanishes at the pinned slots comes from the qubits of the code. -/
lemma bdlPushChain_bdlPullChain {h : BoxSlot3D (bdlBoxSide k) qCodeBDL → ZMod 2}
    (hh : ∀ v s, (bdlLocalDescriptor k v).activeSlot s = false → h (v, s) = 0) :
    bdlPushChain k (bdlPullChain k h) = h := by
  funext ⟨v, s⟩
  by_cases hs : (bdlLocalDescriptor k v).activeSlot s = true
  · obtain ⟨q, hq⟩ := exists_bdlQubitSiteSlot_eq hs
    rw [← hq, bdlPushChain_apply_bdlQubitSiteSlot]
    rfl
  · rw [Bool.not_eq_true] at hs
    rw [Lattice.bdlPushChain_eq_zero_of_inactive _ hs, hh v s hs]

/-- Transfer of chains to the slots is additive. -/
lemma bdlPushChain_add (c d : BDLWeldedQubit k → ZMod 2) :
    bdlPushChain k (c + d) = bdlPushChain k c + bdlPushChain k d := by
  funext p
  dsimp only [bdlPushChain, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- The support of an `X`-check of the welded code, seen on the slots, is the support of the
corresponding check of the lattice Hamiltonian. -/
lemma descriptorCheckXChain_eq (mX : BDLWeldedCheckX k) :
    descriptorCheckXChain (bdlLocalDescriptor k) (bdlCheckXPair k mX).1 (bdlCheckXPair k mX).2 =
      bdlPushChain k ((bdlWeldedCode k).checkX mX) := by
  classical
  funext p
  by_cases hp : p ∈ Finset.univ.image (bdlQubitSiteSlot k)
  · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    rw [bdlPushChain_apply_bdlQubitSiteSlot]
    exact descriptorCheckXChain_bdlQubitSiteSlot_eq k mX _ rfl q
  · rw [bdlPushChain_eq_zero_of_not_mem_image k _ p hp, descriptorCheckXChain, ite_eq_right_iff]
    rintro ⟨_, nb, _, h_sh, h_mask⟩
    dsimp only [bdlLocalDescriptor, bdlLocalDescriptorOfPlacement] at h_mask
    rw [Bool.and_eq_true] at h_mask
    obtain ⟨_, q, _, _, hq, _⟩ := decide_eq_true_iff.mp h_mask.2
    refine absurd (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩) hp
    exact hq.trans (Prod.ext h_sh rfl)

/-- The ground projection absorbs the flip by a sum of `X`-checks of the welded code. -/
lemma weylPauliX_boundary_mul_P0 (d : BDLWeldedCheckX k → ZMod 2) :
    weylPauliX (bdlPushChain k (checkGen (dualCode (bdlWeldedCode k)) d)) *
      (bdlInhomogeneousSystem k).P0 = (bdlInhomogeneousSystem k).P0 := by
  classical
  have h1 : bdlPushChain k (checkGen (dualCode (bdlWeldedCode k)) d) =
      ∑ mX, d mX • descriptorCheckXChain (bdlLocalDescriptor k)
        (bdlCheckXPair k mX).1 (bdlCheckXPair k mX).2 := by
    funext p
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, descriptorCheckXChain_eq, smul_eq_mul]
    dsimp only [bdlPushChain]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · exact Finset.sum_congr rfl fun mX _ => mul_comm _ _
    · simp
  rw [h1]
  refine weylPauliX_finset_sum_mul_eq (E := ℂ) Finset.univ d _ _ fun mX _ _ => ?_
  refine weylPauliX_descriptorCheckXChain_mul_P0 (bdlLocalDescriptor k) _ _ _ ?_
  rw [numXChecks_val_eq_card_fiber]
  exact bdlCheckXLocalRank_lt_card k mX

end Chains

/-! ## The dimension of the ground space -/

section GroundSpace

variable {k : ℕ}

/-- The configurations at which a ground state does not vanish come from cycles of the welded
code. -/
lemma cycle_of_apply_ne_zero
    {v : ManyBodyHilbertSpace (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL))}
    (hv : (bdlInhomogeneousSystem k).P0 v = v)
    {σ : ManyBodyConfig (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL))}
    (hσ : v.ofLp σ ≠ 0) :
    bdlPushChain k (bdlPullChain k (codeConfigBits σ)) = codeConfigBits σ ∧
      syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k (codeConfigBits σ)) = 0 := by
  constructor
  · refine bdlPushChain_bdlPullChain fun u s hs => ?_
    have h1 := sum_mul_codeConfigBits_eq_zero
      (weylPauliZ_singleSlotChain_mul_P0 (bdlLocalDescriptor k)
        (bdlLocalDescriptor_validDescriptorField k) u s hs) hv hσ
    rw [Finset.sum_eq_single (u, s)] at h1
    · simpa [singleSlotChain] using h1
    · intro p _ hp
      simp [singleSlotChain, hp]
    · exact fun h => absurd (Finset.mem_univ _) h
  · funext mZ
    have hlt : (bdlCheckZPair k mZ).2.val <
        (bdlLocalDescriptor k (bdlCheckZPair k mZ).1).numZChecks.val := by
      rw [numZChecks_val_eq_card_fiber]
      exact bdlCheckZLocalRank_lt_card k mZ
    have h1 := sum_mul_codeConfigBits_eq_zero
      (weylPauliZ_descriptorCheckZChain_mul_P0 (bdlLocalDescriptor k)
        (bdlLocalDescriptor_validDescriptorField k) _ _ hlt) hv hσ
    have h2 : bdlCheckZSlot k mZ ∉ flipSet k (0, codeConfigBits σ) := by
      rw [Lattice.mem_flipSet]
      change ¬ (_ && decide (_ ≠ 0)) = true
      rw [Bool.and_eq_true]
      exact fun h3 => of_decide_eq_true h3.2 h1
    rw [Lattice.bdlCheckZSlot_mem_flipSet, not_not] at h2
    exact h2

/-- The two configurations that determine a ground state: the zero configuration and its flip
by the bare logical operator. -/
def refConfig (k : ℕ) (t : Bool) :
    ManyBodyConfig (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL)) :=
  if t then flipCodeConfig (bdlPushChain k (bdlWeldedLX k)) (zeroConfig _ _) else zeroConfig _ _

/-- A nonzero amplitude of a ground state equals one of its two reference amplitudes. -/
lemma exists_apply_eq
    {v : ManyBodyHilbertSpace (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL))}
    (hv : (bdlInhomogeneousSystem k).P0 v = v)
    {σ : ManyBodyConfig (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL))}
    (hσ : v.ofLp σ ≠ 0) : ∃ t, v.ofLp σ = v.ofLp (refConfig k t) := by
  obtain ⟨h1, h2⟩ := cycle_of_apply_ne_zero hv hσ
  have hU := hasUniqueLogicalHomology_bdlWelded k
  rcases _root_.zmod2_eq_zero_or_one
    (dualPairing (bdlWeldedLZ k) (bdlPullChain k (codeConfigBits σ))) with h0 | h0
  · obtain ⟨d, hd⟩ := (hU.h_exact_X _ h2).mpr h0
    refine ⟨false, ?_⟩
    have h3 := apply_flipCodeConfig (weylPauliX_boundary_mul_P0 d) hv (zeroConfig _ _)
    rw [hd, h1, flipCodeConfig_codeConfigBits] at h3
    exact h3
  · have h4 : syndrome (dualCode (bdlWeldedCode k))
        (bdlPullChain k (codeConfigBits σ) + bdlWeldedLX k) = 0 := by
      rw [map_add, h2, hU.h_syn_X, add_zero]
    have h5 : dualPairing (bdlWeldedLZ k)
        (bdlPullChain k (codeConfigBits σ) + bdlWeldedLX k) = 0 := by
      rw [dualPairing_add_right_zmod2, h0, hU.h_pair]
      decide
    obtain ⟨d, hd⟩ := (hU.h_exact_X _ h4).mpr h5
    refine ⟨true, ?_⟩
    have h3 := apply_flipCodeConfig (weylPauliX_boundary_mul_P0 d) hv (refConfig k true)
    have h6 : bdlPushChain k (checkGen (dualCode (bdlWeldedCode k)) d) +
        bdlPushChain k (bdlWeldedLX k) = codeConfigBits σ := by
      have h7 : bdlWeldedLX k + bdlWeldedLX k = 0 :=
        funext fun q => CharTwo.add_self_eq_zero (bdlWeldedLX k q)
      rw [← bdlPushChain_add, hd, add_assoc, h7, add_zero, h1]
    rw [refConfig, ite_eq_left rfl, ← flipCodeConfig_add, h6, flipCodeConfig_codeConfigBits]
      at h3
    rw [h3, refConfig, ite_eq_left rfl]

/-- The ground space of the memory Hamiltonian has dimension at most two. -/
lemma groundDegeneracy_le_two (k : ℕ) : (bdlInhomogeneousSystem k).groundDegeneracy ≤ 2 := by
  let f : (bdlInhomogeneousSystem k).groundSpace →ₗ[ℂ] (Bool → ℂ) :=
    (LinearMap.pi fun t => (EuclideanSpace.proj (refConfig k t) :
      ManyBodyHilbertSpace (UniformSite3D (bdlBoxSide k) (CodeSlotConfig qCodeBDL)) →L[ℂ]
        ℂ).toLinearMap) ∘ₗ (bdlInhomogeneousSystem k).groundSpace.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun v hv => ?_
    have hP : (bdlInhomogeneousSystem k).P0 v.1 = v.1 :=
      ((bdlInhomogeneousSystem k).mem_groundSpace_iff_main (fun _ => le_rfl) v.1).mp v.2
    refine Subtype.ext ?_
    ext σ
    by_contra hσ
    obtain ⟨t, ht⟩ := exists_apply_eq hP hσ
    exact hσ (ht.trans (congrFun hv t))
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_bool] at h1
  exact h1

/-- **The ground space of the memory Hamiltonian is two-dimensional.** -/
theorem groundDegeneracy_eq_two (k : ℕ) :
    (bdlInhomogeneousSystem k).groundDegeneracy = 2 := by
  refine le_antisymm (groundDegeneracy_le_two k) ?_
  obtain ⟨hZ, hX, hanti, -, -⟩ := bdl_bare_logical_props k (bdlWeldedLZ k) (bdlWeldedLX k)
    (syndrome_bdlWeldedLZ k) (syndrome_bdlWeldedLX k) (dualPairing_bdlWeldedLZ_bdlWeldedLX k)
  exact Part1TwoAxisMemorySynthesis.two_le_groundDegeneracy_of_anticommuting_logicals _ _ _
    hZ.2.1 hZ.2.2.1 hZ.2.2.2 hX.2.1 hX.2.2.1 hanti

end GroundSpace

end BulkGapGroundSpace

end SharedBath
