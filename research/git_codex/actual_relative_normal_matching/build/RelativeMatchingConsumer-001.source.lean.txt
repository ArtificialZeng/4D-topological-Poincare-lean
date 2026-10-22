import RelativeMatchingMain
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



/-- Literal expansion of the original target, including every unchanged source point
and every original ambient tangent vector. No comparison or extension premise. -/
theorem relative_matching_raw_consumer :
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta),
    ∃ D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he),
      ∀ z : complexLens,z.val∉relativePatchInterior τ ε →
        ∀ v : TangentSpace JFour (B.beta z),
          (D.integer.diskCoordinates ⟨z,Submodule.Quotient.mk v⟩).2=
          (D'.diskCoordinates ⟨z,Submodule.Quotient.mk
            (tangentSpaceCast JFour (B.beta z) (B'.beta z) v)⟩).2 := by
  exact actualRelativeMatchingTarget_holds
    (X:=X) (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) (A:=A) (E:=E)
    (W:=W) (F:=F) (N:=N)

/-- The completed producer has exactly the immutable original proposition. -/
theorem original_primary_consumer :
    ActualPrescribedFramingConsumerSpec.relativeCoordinateMatchingTarget
      (X:=X) (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) (A:=A) (E:=E)
      (W:=W) (F:=F) (N:=N) := actualRelativeMatchingTarget_holds

end Poincare4D.ActualRelativeNormalMatching
