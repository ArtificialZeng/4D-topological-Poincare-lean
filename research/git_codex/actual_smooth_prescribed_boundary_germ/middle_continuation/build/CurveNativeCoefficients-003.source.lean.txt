import MiddleGermNextTarget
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
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle

local instance realOpenCharted (J : Opens ℝ) : ChartedSpace ℝ (J : Set ℝ) :=
  inferInstanceAs (ChartedSpace ℝ J)

/-- Native quotient coefficients along a genuine smooth curve, with its actual
moving base. The pullback chart has precisely the tangent chart fiber coordinate. -/
theorem coefficient_along_curve_smoothAt
    {d : ℂ → X} {hd : ContMDiff IPlane JFour ∞ d} {K : Set ℂ}
    (C : SmoothNormalCoordinateData d hd K) (J : Opens ℝ)
    (c : ↥(J : Set ℝ) → C.room.omega)
    (v : ∀ t : (J : Set ℝ), TangentSpace JFour (d (c t))) (t : (J : Set ℝ))
    (hc : ContMDiffAt 𝓘(ℝ,ℝ) IPlane ∞ c t)
    (hv : ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
      (fun u => (⟨d (c u), v u⟩ : TangentBundle JFour X)) t) :
    ContMDiffAt 𝓘(ℝ,ℝ) IPlane ∞
      (fun u => basisCoordinate (C.basis (c u)) (Submodule.Quotient.mk (v u))) t := by
  let Ω := C.room.omega
  letI : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  letI := normalFiberBundle hd (Ω : Set ℂ) C.charts
  letI := normalVectorBundle hd (Ω : Set ℂ) C.charts
  letI := quotient_contMDiffVectorBundle hd Ω C.charts
  have hp : ContMDiffAt 𝓘(ℝ,ℝ) (IPlane.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun u => (⟨c u, v u⟩ : NativePullback d (Ω : Set ℂ))) t := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    exact ⟨hc,(Bundle.contMDiffAt_totalSpace.mp hv).2⟩
  have hq := (nativeQuotient_contMDiff Ω d hd C.charts).contMDiffAt.comp_of_eq hp rfl
  exact (C.smooth.1.contMDiffAt.comp_of_eq hq rfl).snd

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
