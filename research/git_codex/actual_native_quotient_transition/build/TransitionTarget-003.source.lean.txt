import RawInsertionConsumer
import PrescribedRelativeEulerTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeQuotientTransition
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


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



abbrev complexLens : Set ℂ := planeCoordinates ⁻¹' lens

/-- Actual source/derivative data only; no normal-coordinate success field. -/
structure PatchDisk (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool)
    (d : ℂ→X) where
  epsilon_pos : 0<ε
  source_mem : ∀ q∈rectangle, sourceMap τ ε q∈complexLens
  chart_mem : ∀ q∈rectangle, affine τ ε (patch sg q)∈room.chart.source
  point_eq : ∀ q∈rectangle, d (sourceMap τ ε q)=nativePatch room τ ε sg q
  derivative_eq : ∀ q∈rectangle,
    mfderiv IPlane JFour d (sourceMap τ ε q)=
      (tangentSpaceCast JFour (nativePatch room τ ε sg q) (d (sourceMap τ ε q)) :
        TangentSpace JFour (nativePatch room τ ε sg q) →L[ℝ] TangentSpace JFour (d (sourceMap τ ε q))) ∘L
      ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q))) ∘L
        ((fderiv ℝ (affine τ ε ∘ patch sg) q) ∘L fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)))

def nativeValue {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d)
    (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (q : rectangle) (w : ActualBoundaryTwistStrip.Four) : ℂ :=
  (e ⟨⟨sourceMap τ ε q.val,G.source_mem q.val q.property⟩,
    Submodule.Quotient.mk (tangentSpaceCast JFour
      (room.chart (affine τ ε (patch sg q.val))) (d (sourceMap τ ε q.val))
      (mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q.val)) (ε • w)))⟩).2

def transitionLaws {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens))) : Prop :=
  ∃ L : rectangle→(ℂ ≃L[ℝ]ℂ),
    Continuous (fun p : rectangle × ℂ =>L p.1 p.2) ∧
    Continuous (fun p : rectangle × ℂ =>(L p.1).symm p.2) ∧
    (∀ q w, nativeValue G e q w=L q (modelReading sg q.val w)) ∧
    (∀ q, orientationSign (L q)=1 ∨ orientationSign (L q)= -1)

def nativeQuotientTransitionTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool)
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (_hr : ∀ z∈complexLens, Injective (mfderiv IPlane JFour d z))
    (_hi : ∀ z∈complexLens, JFour.IsInteriorPoint (d z))
    (G : PatchDisk room τ ε sg d)
    (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (_he : e.baseSet=univ) (_hlin : e.IsLinear ℝ), transitionLaws G e

/-- Full original-data consumer: room, new disks and patch derivative data are PRODUCED. -/
def originalNativeQuotientTransitionTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N) (U : Set X), IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ) (χ : ℝ→ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane) (β : Bool→ℂ→X),
      fittingData room U τ ε V ∧ insertionLaws room τ ε η χ V D β ∧
      ∀ sg, ∃ G : PatchDisk room τ ε sg (β sg),
        ∀ (e : Trivialization ℂ (π ℂ (NormalFiber (β sg) complexLens))),
          e.baseSet=univ → e.IsLinear ℝ → transitionLaws G e
end Poincare4D.ActualNativeQuotientTransition
