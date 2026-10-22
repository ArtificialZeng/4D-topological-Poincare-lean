import RawNativeFittingConsumer
import FullRoomConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalBoundaryTwistInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


def sourceMap (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane) : ℂ :=
  planeCoordinates.symm (oldSource τ ε q)
def inverseSource (τ ε : ℝ) (z : ℂ) : ActualBoundaryTwistStrip.Plane :=
  let p := lowerRibbonSource.symm (planeCoordinates z)
  ((p.2-1/2)/ε+τ,p.1/ε)
def cutPatch (χ : ℝ→ℝ) (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) : ActualBoundaryTwistStrip.Four :=
  straightBaseline q+χ q.2 • (patch sg q-straightBaseline q)
def sourceSupport (η : ℝ) : Set ActualBoundaryTwistStrip.Plane :=
  Icc (1/4:ℝ) (3/4) ×ˢ Icc (-η) (1:ℝ)
def negativeCutoff (η : ℝ) : ℝ→ℝ := fun v=>Real.smoothTransition (2*(v+η)/η)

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


def insertionLaws (room : NativeRoom A E W F N B) (τ ε η : ℝ) (χ : ℝ→ℝ)
    (V D : Set ActualBoundaryTwistStrip.Plane) (β : Bool→ℂ→X) : Prop :=
  0<η ∧ χ=negativeCutoff η ∧ ContDiff ℝ ∞ χ ∧
  (∀ v, 0≤χ v ∧ χ v≤1) ∧ (∀ v, -η/2≤v → χ v=1) ∧ (∀ v, v≤-η → χ v=0) ∧
  ContDiff ℝ ∞ (sourceMap τ ε) ∧ ContDiff ℝ ∞ (inverseSource τ ε) ∧
  (∀ q, inverseSource τ ε (sourceMap τ ε q)=q) ∧
  (∀ z, sourceMap τ ε (inverseSource τ ε z)=z) ∧
  IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
  IsCompact (sourceMap τ ε '' sourceSupport η) ∧
  (∀ sg q, q∈D → affine τ ε (cutPatch χ sg q)∈room.chart.source) ∧
  (∀ q∈D, planeCoordinates (sourceMap τ ε q)∈lens → 0≤q.2) ∧
  ∀ sg,
    ContMDiff IPlane JFour ∞ (β sg) ∧
    EqOn (β sg) (fun z=>room.chart (affine τ ε (cutPatch χ sg (inverseSource τ ε z))))
      (sourceMap τ ε '' D) ∧
    (∀ q∈rectangle, β sg (sourceMap τ ε q)=nativePatch room τ ε sg q) ∧
    (∀ z∈planeCoordinates ⁻¹' frontier lens, β sg z=B.beta z) ∧
    EqOn (β sg) B.beta
      (sourceMap τ ε '' (D ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, z∉sourceMap τ ε '' sourceSupport η → β sg z=B.beta z) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour (β sg) z)) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, JFour.IsInteriorPoint (β sg z)) ∧
    (∀ q∈rectangle,
      mfderiv IPlane JFour (β sg) (sourceMap τ ε q)=
        (tangentSpaceCast JFour (nativePatch room τ ε sg q) (β sg (sourceMap τ ε q)) :
          TangentSpace JFour (nativePatch room τ ε sg q) →L[ℝ]
          TangentSpace JFour (β sg (sourceMap τ ε q))) ∘L
        ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q))) ∘L
          ((fderiv ℝ (affine τ ε ∘ patch sg) q) ∘L
            fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q))))

/-- Full original telescope: NativeRoom is produced internally, never an input. -/
def globalBoundaryTwistInsertionTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N) (U : Set X),
    IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ) (χ : ℝ→ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane) (β : Bool→ℂ→X),
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      insertionLaws room τ ε η χ V D β
end Poincare4D.ActualGlobalBoundaryTwistInsertion
