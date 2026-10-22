import ActualMiddleCoefficients

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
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

open ActualZeroFramingNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualSmoothNormalTrivialization

open ActualMiddleGermNextSpec

theorem middleScalarStripTarget_holds :
    middleScalarStripTarget (X:=X) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B B' theta room τ ε sg U V G e he D' side
  let Ω : Set ℂ := {z | (planeCoordinates z).1 ∈ Ioo (0:ℝ) 1}
  have hx : ContMDiff IPlane 𝓘(ℝ,ℝ) ∞ (fun z : ℂ => (planeCoordinates z).1) :=
    planeCoordinates.contDiff.fst.contMDiff
  refine ⟨Ω,isOpen_Ioo.preimage hx.continuous,?_,?_,?_⟩
  · intro t h0 h1
    change (planeCoordinates (edgeSource side t)).1 ∈ Ioo (0:ℝ) 1
    have ht : 0 < (t:ℝ) ∧ (t:ℝ)<1 := by
      constructor <;> linarith [endpointRoom_pos E]
    cases side <;> simpa [edgeSource] using ht
  · exact (middleCurveCoefficient_smooth G D' side).comp hx.contMDiffOn (fun z hz => hz)
  · intro t h0 h1
    have hxv : (planeCoordinates (frontierBase (physicalEdge side t))).1=(t:ℝ) := by
      rw [←edgeSource_physical]
      cases side <;> simp [edgeSource]
    unfold middleStripCoefficient
    rw [hxv]
    exact middleCurveCoefficient_value G D' side t h0 h1

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
