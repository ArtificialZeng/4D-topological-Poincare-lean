import TwistGeometryTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeTwistGeometry
open ActualRelativeNormalCoordinates
open ActualInsertedPrescribedInteger
open ActualPrescribedFramingConsumerSpec
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



/-- Corrected ORIGINAL target: support V and D are unchanged; the separately
produced plateau neighborhood Vg carries the uncut geometry. No new inputs. -/
def geometryNeighborhoodTarget : Prop :=
  ∀ (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e),EndpointCompatibility E →
  ∀ U : Set X,IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
      (τ ε η : ℝ) (χ : ℝ→ℝ) (V D Vg : Set ActualBoundaryTwistStrip.Plane)
      (Bnew : Bool→InsertedDisk (X:=X)),
      ActualPrescribedFramingConsumerSpec.LiteralTheta theta ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      (∀ sg,(Bnew sg).beta=ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg) ∧
      ActualGlobalBoundaryTwistInsertion.insertionLaws room τ ε η χ V D (fun sg=>(Bnew sg).beta) ∧
      Vg=D ∩ {q | -η/2<q.2} ∧ IsOpen Vg ∧ rectangle⊆Vg ∧ Vg⊆V ∧
      fittingData room U τ ε Vg ∧ nativeLaws room τ ε Vg ∧ originalGermLaws room τ ε Vg ∧
      ∀ sg,Nonempty (RelativeTwistGeometry B (Bnew sg) theta room τ ε sg U Vg)
end Poincare4D.ActualRelativeTwistGeometry
