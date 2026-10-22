import CornerPullbackGerms
import PrescribedNormalCompletion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec

open ActualSmoothNormalTrivialization
variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
  {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
  (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he))

/-- The produced corner native germ has genuinely smooth coefficients in the
SAME moving D' frame, at the same complex source point. -/
theorem zero_corner_coefficient_smoothAt (z : ℂ) (hz : z∈complexLens)
    (hK : planeCoordinates z∈interior B.K) (hP : planeCoordinates z∈zeroPatch E.edges.F.width) :
    ContMDiffAt IPlane IPlane ∞ (originalCoefficient D'.coordinates (zeroSourceField E B'.beta)) z :=
  originalCoefficient_contMDiffAt D'.coordinates _
    (z:=⟨z,D'.coordinates.room.contains hz⟩) (zeroSourceField_smoothAt G z hz hK hP)

theorem one_corner_coefficient_smoothAt (z : ℂ) (hz : z∈complexLens)
    (hK : planeCoordinates z∈interior B.K) (hP : planeCoordinates z∈onePatch E.edges.F.width) :
    ContMDiffAt IPlane IPlane ∞ (originalCoefficient D'.coordinates (oneSourceField E B'.beta)) z :=
  originalCoefficient_contMDiffAt D'.coordinates _
    (z:=⟨z,D'.coordinates.room.contains hz⟩) (oneSourceField_smoothAt G z hz hK hP)

/-- Actual smooth-frame coefficients agree with the supplied literal D'
quotient trivialization on the SAME source, rather than an arbitrary frame. -/
theorem originalCoefficient_disk_value (u : ∀ z : ℂ,TangentSpace JFour (B'.beta z)) (z : complexLens) :
    originalCoefficient D'.coordinates u z=(D'.diskCoordinates ⟨z,Submodule.Quotient.mk (u z)⟩).2 := by
  rw [D'.coordinate_restrict,globalTrivialization_apply]
  exact originalCoefficient_on_room D'.coordinates u ⟨z,D'.coordinates.room.contains z.property⟩
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
