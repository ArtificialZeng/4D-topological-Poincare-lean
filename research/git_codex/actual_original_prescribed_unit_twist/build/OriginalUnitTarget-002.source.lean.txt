import UnitChoiceCore
import GeometryNeighborhoodMain
import InsertedCollarFinal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalPrescribedUnitTwist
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




open ActualNativeRatioTraceSpec ActualOldBaselineZeroWinding ActualNativePatchBoundaryIndex
open ActualPrescribedRelativeEulerAssembly ActualNativeBoundaryRatioTraces
/-- ORIGINAL inputs only. Both literal disks and their actual geometric collars
are produced before the old normal coordinates and desired plus/minus one change are chosen. -/
def originalPrescribedUnitTwistTarget : Prop :=
  ∀ (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e), EndpointCompatibility E →
  ∀ U : Set X, IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
      (τ ε η : ℝ) (χ : ℝ→ℝ) (V D Vg : Set ActualBoundaryTwistStrip.Plane)
      (Bn : Bool→InsertedDisk (X:=X)),
      LiteralTheta theta ∧
      fittingData room U τ ε V ∧ originalGermLaws room τ ε V ∧
      (∀ sg,(Bn sg).beta=replacement room τ ε η D sg) ∧
      insertionLaws room τ ε η χ V D (fun sg=>(Bn sg).beta) ∧
      Vg=D ∩ {q | -η/2<q.2} ∧
      ∃ G : ∀ sg,RelativeTwistGeometry B (Bn sg) theta room τ ε sg U Vg,
        (∀ sg, ∃ C : WholeCollar O T Q S a b A,
          C.map=(fun z=>(Bn sg).beta (planeCoordinates.symm z)) ∧
          (∀ z∈C.neighborhood,JFour.IsInteriorPoint (C.map z)) ∧
          (C.map =ᶠ[𝓝 ((0:ℝ),(0:ℝ))] W.collar.map) ∧
          (C.map =ᶠ[𝓝 ((1:ℝ),(0:ℝ))] W.collar.map)) ∧
        ∀ Dold : WholeBoundaryIntegerData B e he theta,
          ∀ k : ℤ,k=1 ∨ k= -1 →
            ∃ (sg : Bool) (Dnew : ActualIntegerFramingData (Bn sg).beta (Bn sg).smooth
              ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
              (insertedSigma (G sg) e he)),
              RelativeCoordinateAgreement (G sg) e he Dold Dnew ∧
              integerWinding Dnew.loop=integerWinding Dold.integer.loop+k

#print axioms originalPrescribedUnitTwistTarget
end Poincare4D.ActualOriginalPrescribedUnitTwist
