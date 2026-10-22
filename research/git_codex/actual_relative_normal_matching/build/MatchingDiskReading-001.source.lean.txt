import MatchingSmooth
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalMatching
open ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



variable {d0 d1 : ℂ→X} {hd0 : ContMDiff IPlane JFour ∞ d0}
  {hd1 : ContMDiff IPlane JFour ∞ d1} {K : Set ℂ}
  {e0 : K ≃ₜ ClosedDisk} {sigma0 : ActualBoundarySection d0 K e0}

/-- Arbitrary OLD integer disk coordinates are connected using their actual
coordinate_restrict law, never replaced with newly chosen OLD coordinates. -/
theorem comparisonMatrix_disk_identity
    (D : ActualIntegerFramingData d0 hd0 K e0 sigma0)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (z : K)
    (hz : z.val∈equalityRoom D.coordinates C1) (v : TangentSpace JFour (d0 z)) :
    (D.diskCoordinates ⟨z,Submodule.Quotient.mk v⟩).2=
      comparisonMatrix D.coordinates C1 z
        ((diskTrivialization C1 ⟨z,Submodule.Quotient.mk
          (tangentSpaceCast JFour (d0 z) (d1 z) v)⟩).2) := by
  rw [D.coordinate_restrict,globalTrivialization_apply]
  exact (comparisonMatrix_coordinate D.coordinates C1 z hz v).symm

end Poincare4D.ActualRelativeNormalMatching
