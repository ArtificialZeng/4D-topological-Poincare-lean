import RectangleZeroTarget
import WholeBoundaryIndexCore
import BaselineReadingCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOldBaselineZeroWinding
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



open ActualOldBaselineNormalReading

def complexToPlane : C(RectangleRadialExcision.rectangle,ClosedBoundaryTwistPatch.rectangle) :=
  ⟨fun q=>⟨ActualTwistWholeBoundaryIndex.planeOf q.val,
      (ActualTwistWholeBoundaryIndex.planeOf_mem q.val).mpr q.property⟩,
    ((Complex.continuous_re.prodMk Complex.continuous_im).comp
      continuous_subtype_val).subtype_mk _⟩

def rectangleBoundary (bdy : Circle ≃ₜ frontier RectangleRadialExcision.rectangle) :
    C(Circle,RectangleRadialExcision.rectangle) :=
  ⟨fun z=>⟨(bdy z).val,RectangleExcisionTakeover.rectangle_closed.closure_subset
      (frontier_subset_closure (bdy z).property)⟩,
    (continuous_subtype_val.comp bdy.continuous).subtype_mk _⟩

def oldComplexBaseline {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X}
    {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta) : C(RectangleRadialExcision.rectangle,Punctured) :=
  (oldBaselineReading G e he D).comp complexToPlane

/-- Literal old native reading produced from the SAME original disk, not assumed nonzero. -/
def nativeBaselineZeroTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta),
    ∀ (bdy : Circle ≃ₜ frontier RectangleRadialExcision.rectangle),
      integerWinding ((oldComplexBaseline G e he D).comp (rectangleBoundary bdy))=0 ∧
      ∀ numerator : C(Circle,Punctured),
        integerWinding (ActualLoopRatioWinding.loopQuotient numerator
          ((oldComplexBaseline G e he D).comp (rectangleBoundary bdy)))=integerWinding numerator

end Poincare4D.ActualOldBaselineZeroWinding
