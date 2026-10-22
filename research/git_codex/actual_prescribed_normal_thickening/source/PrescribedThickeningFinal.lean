import PrescribedThickeningCore
import IntegerSmoothGermZeroConsumer
import ActualHomotopyZeroExtension
import ContractibleOriginalSource

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedNormalThickening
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


open ActualOriginalZeroPrescribedFraming ActualImmersedNormalThickening
open ActualSmoothPrescribedBoundaryGerm

open ActualPrescribedThickeningNextSpec

open ActualIntegerSmoothPrescribedBoundaryGerm ActualHomotopyZeroExtension

/-- The supplied zero-selected record is preserved throughout the assembly. -/
theorem originalSelectedPrescribedThickeningTarget_holds :
    originalSelectedPrescribedThickeningTarget (X:=X) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B theta hlit e he Dold room Ui τ ε m Z
  obtain ⟨U,hU,hfront,g,hg,hgn,H,hH,hHn,h0,h1,hA⟩ :=
    zero_prescribed_correction_smooth_germ B theta hlit e he Dold room Ui τ ε m Z
  have h0c : ∀ w : Circle, H 0 (circleFrontier e he w)=
      (integerInsertedSigma Z.prescribed e he).value w :=
    fun w => h0 (circleFrontier e he w)
  obtain ⟨Ω,hΩ,hK,u,hu,hun,V0,hV0,hfront0,hsub,hEq⟩ :=
    homotopyZeroExtensionTarget_holds X Z.disk.beta Z.disk.smooth e he
      (integerInsertedSigma Z.prescribed e he) Z.integer g U hU hfront hg hgn
      H hH hHn h0c h1 Z.winding_zero
  letI : ContractibleSpace ActualWholeWhitneyBoundarySection.complexLens := ActualGlobalNormalFrame.contractible_original_source e
  obtain ⟨Tn⟩ := prescribedNativeThickeningTarget_holds X Z.disk.beta Z.disk.smooth
    ActualWholeWhitneyBoundarySection.complexLens (compact_coordinate_preimage isCompact_lens)
    Z.disk.rank Z.disk.interior_target u Ω hΩ hK hu (fun z hz => hun z (hK hz))
  refine ⟨Ω,hΩ,hK,u,hu,hun,Tn,U,hU,hfront,g,hg,hgn,
    V0∩Tn.omega,hV0.inter Tn.omega_open,?_,?_,?_,H,hH,hHn,h0,?_,hA⟩
  · intro p
    exact ⟨hfront0 p,Tn.contains (frontierBase p).property⟩
  · intro z hz
    exact ⟨(hsub hz.1).1,hz.2⟩
  · intro z hz
    exact hEq z hz.1
  · intro p
    exact (h1 p).trans (hEq _ (hfront0 p)).symm

end Poincare4D.ActualPrescribedNormalThickening
#print axioms Poincare4D.ActualPrescribedNormalThickening.originalSelectedPrescribedThickeningTarget_holds
