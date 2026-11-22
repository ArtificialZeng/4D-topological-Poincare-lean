import I3ULinkedInitial
import I3CInnermostCircle

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev HasGeometricCut {B X : Set (W U)} {N : NeatFrontier U X} (E : ExchangeGeometry B N) : Prop :=
  (∃ i : Fin E.presentation.count, Nonempty (InteriorCutCircle N (E.disk i).read)) ∨
    Nonempty (BoundaryCut E)

def LinkedBoundaryEncounterSelectionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    0 < S.complexity →
    (∀ i : Fin S.geometry.presentation.count,
      (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty →
        ¬ diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall) →
    SettledExchange n X ∨ HasGeometricCut S.geometry

theorem linked_boundary_encounter_of_unlinked (R : OriginalRealization U)
    (h : BoundaryEncounterSelectionLeaf R) : LinkedBoundaryEncounterSelectionLeaf R := by
  intro m b n X N S _ hPos hEnc
  exact h m b n X N S hPos hEnc

def LinkedInnermostExchangeSelectionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    0 < S.complexity → SettledExchange n X ∨ HasGeometricCut S.geometry

theorem linked_innermost_exchange_selection_of_boundary_encounters (R : OriginalRealization U)
    (h : LinkedBoundaryEncounterSelectionLeaf R) : LinkedInnermostExchangeSelectionLeaf R := by
  classical
  intro m b n X N S hLink hCount
  by_cases hInt : ∃ i : Fin S.geometry.presentation.count,
    (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty ∧
      diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall
  · obtain ⟨i,hi,hIn⟩ := hInt
    let _ : Finite S.geometry.Components := S.finite_contours
    let _ : Finite (contourComponents N (S.geometry.disk i).read) :=
      Finite.of_injective (fun c => (⟨i,c⟩ : S.geometry.Components)) (by
        intro a b he
        simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using he)
    exact Or.inr (Or.inl ⟨i,innermost_circle_of_finite_interior_contours (S.geometry.disk i) hIn hi⟩)
  · exact h m b n X N S hLink hCount (fun i hi hIn => hInt ⟨i,hi,hIn⟩)

end Poincare4D.H1.Handle.I3U
