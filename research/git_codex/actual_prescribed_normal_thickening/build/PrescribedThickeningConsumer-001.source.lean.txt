import PrescribedThickeningCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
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

/-- Fully expanded unchanged original native telescope. -/
theorem exact_raw_prescribed_native_thickening :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (K : Set ℂ) (_hK : IsCompact K) [ContractibleSpace K]
    (_hr : ∀ z ∈ K, Injective (mfderiv IPlane JFour d z))
    (_hi : ∀ z ∈ K, JFour.IsInteriorPoint (d z))
    (u : ∀ z : ℂ, TangentSpace JFour (d z))
    (O : Set ℂ) (_hO : IsOpen O) (_hKO : K ⊆ O)
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z, u z⟩ : TangentBundle JFour X)) O)
    (_hn : ∀ z ∈ K, (Submodule.Quotient.mk (u z) : DiskNormalQuotient d z) ≠ 0),
    Nonempty (PrescribedThickening d K O u) :=
  prescribedNativeThickeningTarget_holds

end Poincare4D.ActualPrescribedNormalThickening
