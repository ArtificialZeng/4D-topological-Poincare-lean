import BaselineReadingCore
import NativeBoundaryFinal
import LoopRatioTarget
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



/-- SAME original source-rectangle boundary point, using the existing literal
complex-plane/real-plane correspondence. -/
def frontierRectanglePoint (q : frontier RectangleRadialExcision.rectangle) : rectangle :=
  ⟨planeOf q.val,(planeOf_mem q.val).mpr (by
    simpa only [RectangleExcisionTakeover.rectangle_closed.closure_eq] using q.property.1)⟩

def bottomRectanglePoint (u : unitInterval) : rectangle :=
  ⟨((u:ℝ),0),⟨u.property,⟨by norm_num,by norm_num⟩⟩⟩

/-- First actual adapter: the derivative is derived from the genuine open new_patch
and real source inverse, never assumed as a successful additional G field. -/
def relativeGeometryPatchDiskTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V),
    Nonempty (PatchDisk room τ ε sg B'.beta)

/-- Exact pointwise native traces needed by the independent scalar bottom
excision theorem. No successful traces, loop extension, matching producer,
nonzero baseline reading or desired winding equality is a raw premise.
RelativeCoordinateAgreement is the explicit separate C1 output. -/
def nativeRatioTraceTarget : Prop :=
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
      (∀ z : Circle,z.val.im≤0 → loopQuotient D'.loop D.integer.loop z=⟨1,one_ne_zero⟩)

#print axioms frontierRectanglePoint
#print axioms bottomRectanglePoint
#print axioms relativeGeometryPatchDiskTarget
#print axioms nativeRatioTraceTarget
#check @Poincare4D.ActualOldBaselineNormalReading.oldBaselineReading
#check @Poincare4D.ActualNativePatchBoundaryIndex.nativeBoundaryLaws_holds
end Poincare4D.ActualNativeRatioTraceSpec
