import ActualOriginalDisjointEndArcs
import FiniteCompactNeighborhoods

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalDisjointEndArcs

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The SAME actual family has separated open whole-image neighborhoods.
Only compact interval images and Hausdorff compact-compact separation are used. -/
theorem OriginalRegularArcFamily.exists_separated_open_neighborhoods
    {N : ℕ} {D : Set M} {p q : Fin N → M} {γ : Fin N → ℝ → M}
    (hγ : OriginalRegularArcFamily D p q γ) (hD : IsOpen D) :
    ∃ V : Fin N → Set M,
      (∀ i, IsOpen (V i) ∧ γ i '' Icc (0 : ℝ) 1 ⊆ V i ∧ V i ⊆ D) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  apply FiniteCompactNeighborhoods.exists_pairwise_disjoint_open_neighborhoods
    (fun i => γ i '' Icc (0 : ℝ) 1) hD
  · intro i
    exact isCompact_Icc.image (hγ.smooth i).continuous
  · intro i x hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hγ.stays i t ht
  · exact hγ.disjoint

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Both ends of the SAME original realization, using ONE cofinal subsequence,
have actual disjoint regular arc families and disjoint open neighborhoods of
their entire literal compact arc images inside the previous OPEN end regions. -/
theorem exists_original_controlled_separated_end_arcs (R : OriginalRealization U) :
    ∃ j : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      ∀ n : ℕ,
        (∀ {N : ℕ} (p q : Fin N → P),
          Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
          (∀ i, bottom (U : Set P) (p i) ∈ retainedSet R (j (n+1))) →
          (∀ i, bottom (U : Set P) (q i) ∈
            connectedComponentIn (retainedSet R (j (n+1))) (bottom (U : Set P) (p i))) →
          ∃ (γ : Fin N → ℝ → P) (V : Fin N → Set P),
            OriginalRegularArcFamily
              {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ ∧
            (∀ i, IsOpen (V i) ∧ γ i '' Icc (0 : ℝ) 1 ⊆ V i ∧
              V i ⊆ {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))}) ∧
            Pairwise (fun i j => Disjoint (V i) (V j))) ∧
        (∀ {N : ℕ} (p q : Fin N → U),
          Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
          (∀ i, top (U : Set P) (p i) ∈ retainedSet R (j (n+1))) →
          (∀ i, top (U : Set P) (q i) ∈
            connectedComponentIn (retainedSet R (j (n+1))) (top (U : Set P) (p i))) →
          ∃ (γ : Fin N → ℝ → U) (V : Fin N → Set U),
            OriginalRegularArcFamily
              {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ ∧
            (∀ i, IsOpen (V i) ∧ γ i '' Icc (0 : ℝ) 1 ⊆ V i ∧
              V i ⊆ {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))}) ∧
            Pairwise (fun i j => Disjoint (V i) (V j))) := by
  obtain ⟨j, h0, hmono, hcofinal, harcs⟩ := exists_original_controlled_disjoint_end_arcs R
  refine ⟨j, h0, hmono, hcofinal, ?_⟩
  intro n
  obtain ⟨hbot, htop⟩ := harcs n
  constructor
  · intro N p q hend hp hq
    obtain ⟨γ, hγ⟩ := hbot p q hend hp hq
    obtain ⟨V, hV, hVdisj⟩ := hγ.exists_separated_open_neighborhoods
      (isOpen_interior.preimage (bottom (U : Set P)).continuous)
    exact ⟨γ, V, hγ, hV, hVdisj⟩
  · intro N p q hend hp hq
    obtain ⟨γ, hγ⟩ := htop p q hend hp hq
    obtain ⟨V, hV, hVdisj⟩ := hγ.exists_separated_open_neighborhoods
      (isOpen_interior.preimage (top (U : Set P)).continuous)
    exact ⟨γ, V, hγ, hV, hVdisj⟩

end Poincare4D.ActualOriginalDisjointEndArcs
