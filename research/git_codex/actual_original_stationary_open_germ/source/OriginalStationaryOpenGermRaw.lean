import OriginalStationaryOpenGermMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalStationaryOpenGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualOriginalStationarySourceChart ActualHalfDiskLensCoordinates
open ActualHalfDiskSmoothDomainExtension WhitneyBoundaryRealization
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Literal original input consumer. No chart or open shared germ is an input. -/
theorem actual_original_stationary_open_germ :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
    ∃ J : Set ℝ,
      IsOpen J ∧ Icc (-1:ℝ) 1 ⊆ J ∧
      (∀ t ∈ J, (t:ℂ) ∈ c.target) ∧
      (∀ t:ℝ, c.symm (t:ℂ) = γL ((t+1)/2)) ∧
      (∀ t : unitInterval, γL t ∈ c.source ∧ c (γL t) = ((2*(t:ℝ)-1:ℝ):ℂ)) ∧
      (∀ t ∈ J, normalSlice O T a (c.symm (t:ℂ)) =
        globalHalfDiskMap B.beta (UpperArc.circle t)) := originalStationaryOpenGermTarget_holds

#print axioms Poincare4D.ActualOriginalStationaryOpenGerm.actual_original_stationary_open_germ
#print axioms Poincare4D.ActualOriginalStationaryOpenGerm.collar_left_expanded
#print axioms Poincare4D.ActualOriginalStationaryOpenGerm.exists_original_source_open_axis

end Poincare4D.ActualOriginalStationaryOpenGerm
