import OriginalModelDisjointRegularArcs

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalDisjointEndArcs
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualControlledOpenEndPaths

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- One cofinal subsequence of the SAME original realization supplies actual
finite disjoint regular arc families in both previous open physical-end regions.
Only distinct feet and the next-tail actual component relation are inputs. -/
theorem exists_original_controlled_disjoint_end_arcs (R : OriginalRealization U) :
    ∃ j : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      ∀ n : ℕ,
        (∀ {N : ℕ} (p q : Fin N → P),
          Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
          (∀ i, bottom (U : Set P) (p i) ∈ retainedSet R (j (n+1))) →
          (∀ i, bottom (U : Set P) (q i) ∈
            connectedComponentIn (retainedSet R (j (n+1))) (bottom (U : Set P) (p i))) →
          ∃ γ : Fin N → ℝ → P,
            OriginalRegularArcFamily
              {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ) ∧
        (∀ {N : ℕ} (p q : Fin N → U),
          Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
          (∀ i, top (U : Set P) (p i) ∈ retainedSet R (j (n+1))) →
          (∀ i, top (U : Set P) (q i) ∈
            connectedComponentIn (retainedSet R (j (n+1))) (top (U : Set P) (p i))) →
          ∃ γ : Fin N → ℝ → U,
            OriginalRegularArcFamily
              {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ) := by
  obtain ⟨j, h0, hmono, hcofinal, hpaths⟩ := exists_original_controlled_open_end_paths R
  refine ⟨j, h0, hmono, hcofinal, ?_⟩
  intro n
  obtain ⟨hbot, htop, hbotpath, htoppath⟩ := hpaths n
  constructor
  · intro N p q hend hp hq
    exact exists_original_model_disjoint_regular_arcs p q hbot hend
      (fun i => hbotpath (p i) (q i) (hp i) (hq i))
  · intro N p q hend hp hq
    exact exists_original_model_disjoint_regular_arcs p q htop hend
      (fun i => htoppath (p i) (q i) (hp i) (hq i))

end Poincare4D.ActualOriginalDisjointEndArcs
