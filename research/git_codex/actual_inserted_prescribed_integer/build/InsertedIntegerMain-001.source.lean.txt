import InsertedGeometry
import InsertedCircleInteger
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

/-- Refine C4's published producer at its SAME witness-construction site:
select one original room/fitting, one extension domain and its literal two
replacement maps. This exposes the global off-support open germ omitted by
the published insertionLaws projection; no second fitting or map is chosen. -/
theorem actualInsertedPrescribedIntegerTarget_holds :
    actualInsertedPrescribedIntegerTarget (B:=B) := by
  intro e he hcompat U hU hc
  obtain ⟨theta,hlit⟩ := canonical_literal_theta (B:=B) hcompat
  obtain ⟨room,τ,ε,V,h0,h1,ht,hp,hf,hn,hg⟩ :=
    ActualGlobalBoundaryTwistInsertion.selected_original_room_fitting (B:=B) U hU hc
  obtain ⟨η,hη,D,hD,hrect,hKD,hDV,hsource⟩ :=
    ActualGlobalBoundaryTwistInsertion.extension_domain room hf
  refine ⟨theta,room,τ,ε,η,ActualGlobalBoundaryTwistInsertion.negativeCutoff η,V,D,
    insReplacement room τ ε η D,hlit,h0,h1,ht,hp,hf,hn,hg,fun _ => rfl,
    ActualGlobalBoundaryTwistInsertion.actual_insertion_laws room hf hn hg
      hη hD hrect hKD hDV hsource,?_⟩
  intro sg
  exact inserted_prescribed_data_of_geometry theta hlit room τ ε hf.1 sg _
    (replacement_twist_geometry room hf hg hη hD hKD hDV hsource sg) e he
    (ActualGlobalBoundaryTwistInsertion.replacement_rank room hf hη hg hD hKD hDV sg)
    (ActualGlobalBoundaryTwistInsertion.replacement_interior room hsource sg)

end Poincare4D.ActualInsertedPrescribedInteger
