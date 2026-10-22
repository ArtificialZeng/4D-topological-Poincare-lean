import GluingGerms
import NativeRatioScalarConsumer
import BottomRatioExcision
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeBoundaryRatioTraces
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




open ActualNativeRatioTraceSpec

/-- Unchanged first raw target, now supplied by the actual geometric adapter. -/
theorem relativeGeometryPatchDiskTarget_expanded :
∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V),
    Nonempty (PatchDisk room τ ε sg B'.beta) := relativeGeometryPatchDiskTarget_holds

/-- ALL original literal traces; no trace, nonzero or winding-success argument. -/
theorem nativeRatioTraceTarget_expanded :
∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    RelativeCoordinateAgreement G e he D D' →
    ∃ (ell : C(unitInterval,Punctured))
      (rho : C(frontier RectangleRadialExcision.rectangle,Punctured)),
      (0 < 1/2 - ε*τ) ∧ (1/2 + ε*(1-τ) < 1) ∧
      (∀ u : unitInterval,(ell u).val=
        nativeReading G D' (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 /
        baselineValue G e he D (bottomRectanglePoint u)) ∧
      (∀ q : frontier RectangleRadialExcision.rectangle,(rho q).val=
        nativeReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
        baselineValue G e he D (frontierRectanglePoint q)) ∧
      ell 0=⟨1,one_ne_zero⟩ ∧ ell 1=⟨1,one_ne_zero⟩ ∧
      (∀ q : frontier RectangleRadialExcision.rectangle,
        ∀ hq : q.val.re∈Icc (0:ℝ) 1,
        q.val.im=0 → rho q=ell ⟨q.val.re,hq⟩) ∧
      (∀ q : frontier RectangleRadialExcision.rectangle,
        q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2 → rho q=⟨1,one_ne_zero⟩) ∧
      (∀ z : Circle,0≤z.val.im →
        loopQuotient D'.loop D.integer.loop z=
          ell (Set.projIcc 0 1 zero_le_one
            (((ActualWhitneyCircle.circleTime z:ℝ)-1/2)/ε+τ))) ∧
      (∀ z : Circle,z.val.im≤0 → loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩) := nativeRatioTraceTarget_holds

/-- Both genuine producers are supplied; the literal native rho remains visible. -/
theorem actual_native_ratio_scalar_excision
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
  exact trace_supplies_original_scalar_excision
    (nativeRatioTraceTarget_holds (W:=W) (F:=F) (N:=N))
    ActualOriginalBoundaryRatioExcision.bottomRatioExcisionTarget_holds
    B' theta room τ ε sg U V G e he D D' hmatch b hb
end Poincare4D.ActualNativeBoundaryRatioTraces
