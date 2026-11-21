import I3USelectionMarkInvariance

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

abbrev BoundaryEncounterAt {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) : Prop :=
  0 < S.complexity →
    (∀ i : Fin S.geometry.presentation.count,
      (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty →
        ¬ diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall) →
    SettledExchange n X ∨ HasGeometricCut S.geometry

/-- The entire unlinked encounter assertion, including its hypotheses,
is unchanged if only the presentation paths are changed. -/
theorem boundary_encounter_at_iff_of_same_reads {B X : Set (W U)}
    {N : NeatFrontier U X} {n : ℕ} (S T : ExchangeState B n N)
    (e : Fin S.geometry.presentation.count ≃ Fin T.geometry.presentation.count)
    (hr : ∀ i, (T.geometry.disk (e i)).read = (S.geometry.disk i).read)
    (hu : ∀ i, (T.geometry.boundary (e i)).upper = (S.geometry.boundary i).upper) :
    BoundaryEncounterAt S ↔ BoundaryEncounterAt T := by
  have hFib (i : Fin S.geometry.presentation.count) :
      contourComponents N (S.geometry.disk i).read =
        contourComponents N (T.geometry.disk (e i)).read := by rw [hr i]
  have hCount : S.complexity = T.complexity :=
    Nat.card_congr (Equiv.sigmaCongr e (fun i => Equiv.cast (hFib i)))
  have hCut := geometric_cut_iff_of_same_reads e hr hu
  constructor
  · intro h hPos hEnc
    have hPose : 0 < S.complexity := hCount.symm ▸ hPos
    have hEnce (i : Fin S.geometry.presentation.count) :
        (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty →
          ¬ diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall := by
      simpa only [hr i] using hEnc (e i)
    exact (h hPose hEnce).imp_right hCut.mp
  · intro h hPos hEnc
    have hPose : 0 < T.complexity := hCount ▸ hPos
    have hEnce (j : Fin T.geometry.presentation.count) :
        (diskFrontierPreimage N (T.geometry.disk j).read).Nonempty →
          ¬ diskFrontierPreimage N (T.geometry.disk j).read ⊆ cutBall := by
      obtain ⟨i,rfl⟩ := e.surjective j
      simpa only [hr i] using hEnc i
    exact (h hPose hEnce).imp_right hCut.mpr

end Poincare4D.H1.Handle.I3U
