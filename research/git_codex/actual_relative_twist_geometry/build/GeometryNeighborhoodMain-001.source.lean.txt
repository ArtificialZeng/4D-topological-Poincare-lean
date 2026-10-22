import GeometryAssembly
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



/-- Corrected original-data producer. Exactly one old theta, isolated fitting,
negative extension domain, and pair of actual replacement maps is chosen. -/
theorem geometryNeighborhoodTarget_holds : geometryNeighborhoodTarget (B:=B) := by
  intro e he hcompat U hU hc
  obtain ⟨theta,hlit⟩ := ActualTwistedWholePrescribedSection.canonical_literal_theta (B:=B) hcompat
  obtain ⟨room,Ui,τ,ε,V,hUi,hdis,h0,h1,ht,hp,hf,hn,hg⟩ :=
    selected_isolated_fitting (B:=B) U hU hc
  obtain ⟨η,hη,D,hD,hrect,hKD,hDV,hsource⟩ := ActualGlobalBoundaryTwistInsertion.extension_domain room hf
  let Bnew := replacementDisk room hf hg hη hD hKD hDV hsource
  have hfU := fitting_enlarge room hf hUi
  have hsub : plateau η D⊆V := fun _ hq=>hDV hq.1
  refine ⟨theta,room,τ,ε,η,ActualGlobalBoundaryTwistInsertion.negativeCutoff η,V,D,plateau η D,Bnew,
    hlit,h0,h1,ht,hp,hfU,hn,hg,fun _=>rfl,?_,rfl,plateau_open η hD,
    plateau_rectangle hη hrect,hsub,
    fitting_restrict room hfU (plateau_open η hD) (plateau_rectangle hη hrect) hsub,
    native_restrict room hn hsub,germ_restrict room hg hsub,?_⟩
  · exact ActualGlobalBoundaryTwistInsertion.actual_insertion_laws room hf hn hg
      hη hD hrect hKD hDV hsource
  · intro sg
    exact actual_geometry_at_selected_fitting e he theta hlit room hf hn hg hdis hUi
      h0 h1 ht hp hη hD hrect hKD hDV hsource sg
end Poincare4D.ActualRelativeTwistGeometry
