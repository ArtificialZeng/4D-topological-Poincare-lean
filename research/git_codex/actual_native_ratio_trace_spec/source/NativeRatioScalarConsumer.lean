import NativeRatioTraceTarget
import BottomRatioTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeRatioTraceSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
open ActualOldBaselineNormalReading ActualNativeQuotientTransition
open ActualTwistWholeBoundaryIndex ActualLoopRatioWinding
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




/-- Actual scalar consumer, with BOTH still-missing producer theorems explicit.
No original geometric or scalar result is silently treated as proved. -/
theorem trace_supplies_original_scalar_excision
    (htrace : nativeRatioTraceTarget (W:=W) (F:=F) (N:=N))
    (hscalar : ActualOriginalBoundaryRatioExcision.bottomRatioExcisionTarget)
    (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool)
    (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (hmatch : RelativeCoordinateAgreement G e he D D')
    (b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle)
    (hb : ∀ z,(b z).val=RectangleRadialExcision.boundaryPoint τ z) :
    ∃ rho : C(frontier RectangleRadialExcision.rectangle,Punctured),
      (∀ q,(rho q).val=
        nativeReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
        baselineValue G e he D (frontierRectanglePoint q)) ∧
      integerWinding (loopQuotient D'.loop D.integer.loop)=
        -integerWinding (rho.comp ⟨b,b.continuous⟩) := by
  obtain ⟨ell,rho,hlo,hhi,_hell,hrho,h0,h1,hbottom,hsides,hupper,hlower⟩ :=
    htrace B B' theta room τ ε sg U V G e he D D' hmatch
  refine ⟨rho,hrho,?_⟩
  exact hscalar τ ε (by linarith [G.tau_left]) (by linarith [G.tau_right])
    G.fitting.1 hlo hhi b hb ell rho (loopQuotient D'.loop D.integer.loop)
    h0 h1 hbottom hsides hupper hlower

#print axioms trace_supplies_original_scalar_excision
end Poincare4D.ActualNativeRatioTraceSpec
