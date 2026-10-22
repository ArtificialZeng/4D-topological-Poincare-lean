import OriginalPrescribedAssemblyTarget
import IntegerBoundaryClassConsumer
import ZeroLedgerCore
import PrescribedThickeningFinal
import ZeroPrescribedMain
import IntegerLedgerAssembly
import IntegerWholeCollarMain
import IntegerPrescribedMain
import GeneralRelativeMatchingMain
import IntegerCommonOrientationCore
import IntegerTraceTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalPrescribedThickeningAssembly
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


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerPrescribedSection ActualGeneralRelativeMatching
open ActualIntegerUniformFitting ActualIntegerNativeRatioTraces
open ActualIntegerNativeQuotientTransition ActualIntegerCommonOrientation
open ActualOriginalDiskIsolation EndpointFlatTwistStrip


open ActualOriginalZeroPrescribedFraming ActualIntegerPostInsertionLedger ActualIntegerLedgerNextSpec
open ActualIntegerWholeCollar ActualGlobalBoundaryTwistInsertion
open CleanSphereArcs SmoothDisjointSphereArcs SmoothSignedWhitneyBoundaries SignedWhitneyFillings


open ActualZeroCorrectionLedger ActualPrescribedThickeningNextSpec ActualPrescribedNormalThickening ActualIntegerBoundaryClass

theorem originalPrescribedThickeningAssemblyTarget_holds :
    originalPrescribedThickeningAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B theta hlit e he Dold
    f g mate sign P Dfamily G p hleft hright hg U hU hcenter
  obtain ⟨room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,hτl,hτr,hflat,hdflat,hε,
      hall,hOther,m,Z,hledger,hinj,hcross,C,hC,hi,hc0,hc1⟩ :=
    originalZeroLedgerTarget_holds X r s O T Q S a b A γL γR E W F N B theta hlit e he Dold
      f g mate sign P Dfamily G p hleft hright hg U hU hcenter
  have htube : SameDiskPrescribedOutput B theta e he Dold room Ui τ ε m Z :=
    originalSelectedPrescribedThickeningTarget_holds B theta hlit e he Dold room Ui τ ε m Z
  have hclass := original_zero_boundary_class B theta hlit e he Dold room Ui τ ε m Z
  exact ⟨room,Ui,τ,ε,hroom,hread,hUi,hcenterUi,hUiU,hdis,hτl,hτr,hflat,hdflat,hε,
    hall,hOther,m,Z,hledger,hinj,hcross,⟨C,hC,hi,hc0,hc1⟩,htube,hclass⟩

#print axioms originalPrescribedThickeningAssemblyTarget_holds
end Poincare4D.ActualOriginalPrescribedThickeningAssembly
