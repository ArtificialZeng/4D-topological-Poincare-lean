import SameArcDisjointTubes

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalDisjointEndTubes
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualOriginalRegularEndArcs ActualOriginalDisjointEndArcs RegularEmbeddedArcTube

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- SAME R, SAME cofinal j and SAME actual core-arc families on both original
physical ends, thickened into pairwise disjoint true whole closed normal tubes.
No arcs, metrics, frames, tubes or complement paths are terminal inputs. -/
theorem exists_original_controlled_disjoint_end_tubes (R : OriginalRealization U) :
    ∃ j : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      ∀ n : ℕ,
        (∀ {N : ℕ} (p q : Fin N → P),
          Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
          (∀ i, bottom (U : Set P) (p i) ∈ retainedSet R (j (n+1))) →
          (∀ i, bottom (U : Set P) (q i) ∈
            connectedComponentIn (retainedSet R (j (n+1))) (bottom (U : Set P) (p i))) →
          ∃ (γ : Fin N → ℝ → P) (V : Fin N → Set P)
            (T : ∀ i, RegularArcTube
              {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i)),
            OriginalRegularArcFamily
              {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ ∧
            (∀ i, IsOpen (V i) ∧ γ i '' Icc (0 : ℝ) 1 ⊆ V i ∧
              V i ⊆ {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))}) ∧
            Pairwise (fun i j => Disjoint (V i) (V j)) ∧
            (∀ i, (T i).center = γ i) ∧
            (∀ i, tubeRange (T i) ⊆ V i) ∧
            Pairwise (fun i j => Disjoint (tubeRange (T i)) (tubeRange (T j)))) ∧
        (∀ {N : ℕ} (p q : Fin N → U),
          Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
          (∀ i, top (U : Set P) (p i) ∈ retainedSet R (j (n+1))) →
          (∀ i, top (U : Set P) (q i) ∈
            connectedComponentIn (retainedSet R (j (n+1))) (top (U : Set P) (p i))) →
          ∃ (γ : Fin N → ℝ → U) (V : Fin N → Set U)
            (T : ∀ i, RegularArcTube
              {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i)),
            OriginalRegularArcFamily
              {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ ∧
            (∀ i, IsOpen (V i) ∧ γ i '' Icc (0 : ℝ) 1 ⊆ V i ∧
              V i ⊆ {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))}) ∧
            Pairwise (fun i j => Disjoint (V i) (V j)) ∧
            (∀ i, (T i).center = γ i) ∧
            (∀ i, tubeRange (T i) ⊆ V i) ∧
            Pairwise (fun i j => Disjoint (tubeRange (T i)) (tubeRange (T j)))) := by
  letI : SigmaCompactSpace P := original_bottom_sigmaCompact R
  letI : SigmaCompactSpace U := original_top_sigmaCompact R
  obtain ⟨j, h0, hmono, hcofinal, harcs⟩ := exists_original_controlled_separated_end_arcs R
  refine ⟨j, h0, hmono, hcofinal, ?_⟩
  intro n
  constructor
  · intro N p q hend hp hq
    obtain ⟨γ, V, hγ, hV, hVdisj⟩ := (harcs n).1 p q hend hp hq
    obtain ⟨T, hcenter, hrange, hdisj⟩ := exists_disjoint_tubes_for_same_arc_family hγ V hV hVdisj
    exact ⟨γ, V, T, hγ, hV, hVdisj, hcenter, hrange, hdisj⟩
  · intro N p q hend hp hq
    obtain ⟨γ, V, hγ, hV, hVdisj⟩ := (harcs n).2 p q hend hp hq
    obtain ⟨T, hcenter, hrange, hdisj⟩ := exists_disjoint_tubes_for_same_arc_family hγ V hV hVdisj
    exact ⟨γ, V, T, hγ, hV, hVdisj, hcenter, hrange, hdisj⟩

end Poincare4D.ActualOriginalDisjointEndTubes
