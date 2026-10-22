import InsertedIntegerTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedPrescribedInteger
open ActualTwistedWholePrescribedSection ActualNativeTwistFitting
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


local notation "insInverse" => ActualGlobalBoundaryTwistInsertion.inverseSource
local notation "insSource" => ActualGlobalBoundaryTwistInsertion.sourceMap
local notation "insSupport" => ActualGlobalBoundaryTwistInsertion.sourceSupport
local notation "insReplacement" => ActualGlobalBoundaryTwistInsertion.replacement

/-- Literal original circleFrontier and SAME source disk comparison, composed
with the already proved transported whole prescribed section. -/
theorem inserted_prescribed_data_of_geometry
    (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) (τ ε : ℝ) (heps : 0<ε)
    (sg : Bool) (beta : ℂ→X) (G : TwistGeometry room ε τ sg beta)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (hrank : ∀ z∈complexLens,Injective (mfderiv IPlane JFour beta z))
    (hint : ∀ z∈complexLens,JFour.IsInteriorPoint (beta z)) :
    Nonempty (InsertedPrescribedData theta room τ ε sg beta e he) := by
  obtain ⟨hne,hcont⟩ := twistedWholePrescribedSectionTarget_holds
    room ε τ heps theta hlit sg beta G
  let sigma : ActualBoundarySection beta complexLens (sameSourceDiskHomeo e) := {
    value := fun u => Submodule.Quotient.mk (transportedLift theta beta (circleFrontier e he u))
    continuous_value := by
      convert hcont.comp (circleFrontier_continuous e he) using 1
      rfl
    nonzero := fun u => hne (circleFrontier e he u)
  }
  obtain ⟨J⟩ := actualIntegerFramingTarget_holds X beta G.smooth complexLens
    (compact_coordinate_preimage isCompact_lens) (sameSourceDiskHomeo e) hrank hint sigma
  exact ⟨{
    geometry := G
    whole_nonzero := hne
    whole_continuous := hcont
    sigma := sigma
    sigma_value := fun _ => rfl
    integer := J
  }⟩

end Poincare4D.ActualInsertedPrescribedInteger
