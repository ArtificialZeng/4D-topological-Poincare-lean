import SelectedTransitionConsumer
import WholeBoundaryIndexFinal
import LinearWindingNaturality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativePatchBoundaryIndex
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




open ActualNativeQuotientTransition ActualTwistWholeBoundaryIndex ActualIntegerFramingObstruction

def patchCenter (τ : ℝ) (h0 : 1/4<τ) (h1 : τ<3/4) : rectangle :=
  ⟨(τ,1/4), by
    change (τ∈Icc (0:ℝ) 1) ∧ (1/4:ℝ)∈Icc 0 2
    constructor <;> constructor <;> linarith⟩

/-- Literal native loop, same supplied tau and exact actual transition. -/
def nativeBoundaryLaws (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool)
    (d : ℂ→X) (G : PatchDisk room τ ε sg d)
    (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ)
    (h0 : 1/4<τ) (h1 : τ<3/4) : Prop :=
  ∃ L : rectangle→(ℂ ≃L[ℝ]ℂ),
    L=actualTransition G e he hlin ∧
    Continuous (fun p : rectangle × ℂ => L p.1 p.2) ∧
    Continuous (fun p : rectangle × ℂ => (L p.1).symm p.2) ∧
    (∀ q w, nativeValue G e q w=L q (modelReading sg q.val w)) ∧
    ∃ b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle,
      (∀ z, (b z).val=RectangleRadialExcision.boundaryPoint τ z) ∧
      ∃ (hm : ∀ z, planeOf (b z).val∈rectangle) (c : C(Circle,Punctured)),
        (∀ z, (c z).val=nativeValue G e ⟨planeOf (b z).val,hm z⟩ ClosedBoundaryTwistPatch.e1) ∧
        integerWinding c=orientationSign (L (patchCenter τ h0 h1))*modelIndex sg

def nativePatchBoundaryIndexTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool)
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (_hr : ∀ z∈complexLens, Injective (mfderiv IPlane JFour d z))
    (_hi : ∀ z∈complexLens, JFour.IsInteriorPoint (d z))
    (G : PatchDisk room τ ε sg d)
    (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ)
    (h0 : 1/4<τ) (h1 : τ<3/4),
    flatTime τ=1/4 → 0<deriv flatTime τ →
    nativeBoundaryLaws room τ ε sg d G e he hlin h0 h1

def originalNativePatchBoundaryIndexTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N) (U : Set X), IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ) (χ : ℝ→ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane) (β : Bool→ℂ→X)
      (h0 : 1/4<τ) (h1 : τ<3/4),
      flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ insertionLaws room τ ε η χ V D β ∧
      ∀ sg, ∃ G : PatchDisk room τ ε sg (β sg),
        ∀ (e : Trivialization ℂ (π ℂ (NormalFiber (β sg) complexLens)))
          (he : e.baseSet=univ) (hlin : e.IsLinear ℝ),
          nativeBoundaryLaws room τ ε sg (β sg) G e he hlin h0 h1
end Poincare4D.ActualNativePatchBoundaryIndex
