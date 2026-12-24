import SharedBath.BulkGapBand
import SharedBath.BulkGapSpectrum

/-!
# The bulk gap above the two lowest eigenvalues

This file proves that the memory without a bath keeps a gap under weak local perturbations: when
the perturbations have range `R`, multiplicity `d₀` and norm at most `Jstar`, and the level `k` is
large enough, all eigenvalues except the two lowest exceed the second one by at least `1/2`.

The perturbations are collected into a quasi-local perturbation `V` of the memory Hamiltonian.
By the stability theorem of the memory there is a two-dimensional subspace on which the quadratic
form of `H₀ + V` is at most some number `E`, while it is at least `E + 1/2` on the orthogonal
complement. The min-max principle turns this into the statement on the ordered eigenvalues. The
bath Hamiltonian of a one-dimensional bath is a real number, which shifts all eigenvalues.
-/

noncomputable section

open scoped Kronecker Matrix Matrix.Norms.L2Operator InnerProductSpace InnerProduct
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace SharedBath

namespace BulkGap

open BulkGapPerturbation
open CouplingPauli (Op)

section Generic

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The operator of the total Hamiltonian over a one-dimensional bath is the sum of the operators
of its parts, and the bath Hamiltonian contributes a multiple of the identity. -/
lemma reduce_hamiltonian {ι : Type} [Fintype ι]
    (A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (B : Matrix Unit Unit ℂ)
    (V : ι → Matrix (n × Unit) (n × Unit) ℂ) :
    reduce ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm A ⊗ₖ (1 : Matrix Unit Unit ℂ) +
      (1 : Matrix n n ℂ) ⊗ₖ B + ∑ i, V i) = A + ∑ i, reduce (V i) + B () () • 1 := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
    (Matrix.ext fun s s' => ?_)
  rw [symm_reduce_apply, map_add, map_add, map_sum, map_smul, map_one]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    Matrix.one_apply_eq, mul_one, symm_reduce_apply, smul_eq_mul]
  ring

/-- **The gap from a band.** Suppose the operator of `H` is `A + b` for a real number `b`, and the
quadratic form of `A` is at most `E` on a two-dimensional subspace and at least `E + 1/2` on its
orthogonal complement. Then all eigenvalues of `H` except the two lowest exceed the second one by
at least `1/2`. -/
lemma gap_of_band {H : Matrix (n × Unit) (n × Unit) ℂ} {m : ℕ}
    (e : OrderedEigenbasis H (m + 2)) (A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (b : ℝ)
    (hA : reduce H = A + (b : ℂ) • 1) (W : Submodule ℂ (EuclideanSpace ℂ n)) (E : ℝ)
    (hW : Module.finrank ℂ W = 2)
    (hlow : ∀ ψ ∈ W, RCLike.re (inner ℂ ψ (A ψ)) ≤ E * ‖ψ‖ ^ 2)
    (hhigh : ∀ ψ ∈ Wᗮ, (E + 1 / 2) * ‖ψ‖ ^ 2 ≤ RCLike.re (inner ℂ ψ (A ψ)))
    (i : Fin (m + 2)) (hi : 2 ≤ i.val) : e.E 1 + 1 / 2 ≤ e.E i := by
  obtain ⟨φ, hφ⟩ := BulkGapSpectrum.exists_eigenbasis e (reduce H) fun s s' =>
    (symm_reduce_apply H s s').symm
  have hform : ∀ ψ, RCLike.re (inner ℂ ψ (reduce H ψ)) =
      RCLike.re (inner ℂ ψ (A ψ)) + b * ‖ψ‖ ^ 2 := by
    intro ψ
    rw [hA, add_apply, inner_add_right, map_add, re_inner_smul_one]
  have h1 : e.E 1 ≤ E + b := by
    refine BulkGapSpectrum.eigenvalue_le φ (reduce H).toLinearMap e.E e.monotone hφ W (E + b)
      (fun ψ hψ => ?_) 1 ?_
    · have h2 := hlow ψ hψ
      have h3 := hform ψ
      change RCLike.re (inner ℂ ψ (reduce H ψ)) ≤ _
      linarith
    · rw [hW, Fin.val_one]
      exact one_lt_two
  have h2 : E + 1 / 2 + b ≤ e.E i := by
    refine BulkGapSpectrum.le_eigenvalue φ (reduce H).toLinearMap e.E e.monotone hφ W
      (E + 1 / 2 + b) (fun ψ hψ => ?_) i (hW.trans_le hi)
    have h3 := hhigh ψ hψ
    have h4 := hform ψ
    change _ ≤ RCLike.re (inner ℂ ψ (reduce H ψ))
    linarith
  linarith

end Generic

/-- The quadratic form of the operator `A` on the spins of a lattice of side `L` keeps a
two-dimensional band with a gap `1/2` under perturbations of range `R` and strength `J₀`. -/
def HasBand {L q : ℕ} (A : Op L q) (R : ℕ) (J₀ : ℝ) : Prop :=
  ∀ J : ℝ, 0 ≤ J → J ≤ J₀ →
    ∀ V : QuasiLocalPerturbation 3 L (UniformSite3D L (CodeSlotConfig q)),
      V.SatisfiesDecayBound J (cutoff R) →
        ∃ (W : Submodule ℂ (ManyBodyHilbertSpace (UniformSite3D L (CodeSlotConfig q)))) (E : ℝ),
          Module.finrank ℂ W = 2 ∧
          (∀ ψ ∈ W, RCLike.re (inner ℂ ψ ((A + V.totalPerturbation) ψ)) ≤ E * ‖ψ‖ ^ 2) ∧
          ∀ ψ ∈ Wᗮ, (E + 1 / 2) * ‖ψ‖ ^ 2 ≤
            RCLike.re (inner ℂ ψ ((A + V.totalPerturbation) ψ))

/-- **The gap for couplings on a lattice of arbitrary side.** The Hamiltonian `H` is the sum of
the matrix of `A`, of the Hamiltonian `B` of a one-dimensional bath, and of the matrices `V i`,
which are supported on cubes of side at most `R` with multiplicity at most `d₀`. -/
theorem gap_of_hasBand {L q R d₀ m : ℕ} (hL : R ≤ L) {A : Op L q} {J₀ J : ℝ}
    (hA : HasBand A R J₀) (hJ : 0 ≤ J) (hJ₀ : d₀ * J ≤ J₀) {ι : Type} [Fintype ι]
    (V : ι → Matrix ((Box3D L → CodeSlotConfig q) × Unit) ((Box3D L → CodeSlotConfig q) × Unit) ℂ)
    (V_hermitian : ∀ i, (V i).IsHermitian) (hV : ∀ i, ‖V i‖ ≤ J)
    (corner : ι → Box3D L) (side : ι → ℕ) (one_le_side : ∀ i, 1 ≤ side i)
    (side_le : ∀ i, side i ≤ R)
    (supported : ∀ i, ∃ V₀ : Matrix ((boxCube (corner i) (side i) → CodeSlotConfig q) × Unit)
      ((boxCube (corner i) (side i) → CodeSlotConfig q) × Unit) ℂ, ∀ s s' β β',
        V i (s, β) (s', β') = if ∀ x, x ∉ boxCube (corner i) (side i) → s x = s' x then
          V₀ (fun x => s x, β) (fun x => s' x, β') else 0)
    (multiplicity : ∀ x : Box3D L,
      (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀)
    {B : Matrix Unit Unit ℂ} (hB : B.IsHermitian)
    {H : Matrix ((Box3D L → CodeSlotConfig q) × Unit) ((Box3D L → CodeSlotConfig q) × Unit) ℂ}
    (hH : H = (Matrix.toEuclideanCLM (n := Box3D L → CodeSlotConfig q) (𝕜 := ℂ)).symm A ⊗ₖ
      (1 : Matrix Unit Unit ℂ) +
        (1 : Matrix (Box3D L → CodeSlotConfig q) (Box3D L → CodeSlotConfig q) ℂ) ⊗ₖ B + ∑ j, V j)
    (e : OrderedEigenbasis H (m + 2)) (i : Fin (m + 2)) (hi : 2 ≤ i.val) :
    e.E 1 + 1 / 2 ≤ e.E i := by
  let P : QuasiLocalPerturbation 3 L (UniformSite3D L (CodeSlotConfig q)) :=
    ofFamily (fun j => reduce (V j)) corner side (fun j => isSelfAdjoint_reduce (V_hermitian j))
      fun j => by
        obtain ⟨V₀, hV₀⟩ := supported j
        exact isSupportedOn_reduce fun s s' => hV₀ s s' () ()
  have hP : P.SatisfiesDecayBound (d₀ * J) (cutoff R) :=
    satisfiesDecayBound_ofFamily hJ one_le_side side_le (fun j => (norm_reduce_le _).trans (hV j))
      multiplicity
  have hPt : P.totalPerturbation = ∑ j, reduce (V j) :=
    totalPerturbation_ofFamily one_le_side fun j => (side_le j).trans hL
  obtain ⟨W, E, hW, hlow, hhigh⟩ := hA _ (by positivity) hJ₀ P hP
  refine gap_of_band e (A + P.totalPerturbation) (B () ()).re ?_ W E hW hlow hhigh i hi
  have hB' : ((B () ()).re : ℂ) = B () () := Complex.conj_eq_iff_re.mp (hB.apply () ())
  rw [hB', hPt, hH]
  exact reduce_hamiltonian _ _ _

/-- The matrix `H₀` is the matrix of the memory Hamiltonian. -/
lemma H0_eq_mat (k : ℕ) : H0 k = mat (bdlInhomogeneousSystem k).H0 := by
  rw [H0, IndexedCommutingProjectorHamiltonian.H0, mat, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change _ = ((1 : ℝ) : ℂ) • _
  rw [Complex.ofReal_one, one_smul]
  rfl

/-- A cube of side at most `k` fits into the lattice at level `k`. -/
lemma le_sideLength (k : ℕ) : k ≤ sideLength k :=
  (Part1TwoAxisMemorySynthesis.self_le_bdlLambda_pow k).trans (bdlLambda_pow_k_le_bdlBoxSide k)

end BulkGap

open BulkGap in
/-- **The bulk gap.** For weak local perturbations of the memory without a bath, at a sufficiently
large level, every eigenvalue except the two lowest exceeds the second one by at least `1/2`. -/
theorem exists_bulk_gap (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) [Fintype ι] (c : Coupling k Unit ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
      ∀ (m : ℕ) (e : OrderedEigenbasis c.hamiltonian (m + 2)) (i : Fin (m + 2)), 2 ≤ i.val →
        e.E 1 + 1 / 2 ≤ e.E i := by
  obtain ⟨J₀, hJ₀, k₀, h⟩ := BulkGapBand.exists_band R
  have hd : (0 : ℝ) < d₀ + 1 := by positivity
  refine ⟨J₀ / (d₀ + 1), div_pos hJ₀ hd, max k₀ R, fun k hk ι _ c hc m e i hi => ?_⟩
  have hJ : d₀ * (J₀ / (d₀ + 1)) ≤ J₀ := by
    rw [mul_div_assoc', div_le_iff₀ hd]
    nlinarith
  have hH : c.hamiltonian = mat (bdlInhomogeneousSystem k).H0 ⊗ₖ (1 : Matrix Unit Unit ℂ) +
      (1 : Matrix (Spins k) (Spins k) ℂ) ⊗ₖ c.HB + ∑ j, c.V j := by
    rw [Coupling.hamiltonian, H0_eq_mat]
  exact gap_of_hasBand (L := bdlBoxSide k)
    (((le_max_right _ _).trans hk).trans (le_sideLength k))
    (h k ((le_max_left _ _).trans hk)) (div_pos hJ₀ hd).le hJ c.V c.V_hermitian hc c.corner
    c.side c.one_le_side c.side_le c.supported c.multiplicity c.HB_hermitian hH e i hi

end SharedBath
