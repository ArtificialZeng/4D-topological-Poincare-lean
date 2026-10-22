import GeometryIncidence
import GeometryBottom
import ActualRelativeGerms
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



/-- SAME literal C4 replacement, with its already proved smooth/rank/interior fields. -/
def replacementDisk (room : NativeRoom A E W F N B) {τ ε η : ℝ} {Ui : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room Ui τ ε V)
    (hg : originalGermLaws room τ ε V) (hη : 0<η) (hD : IsOpen D)
    (hKD : ActualGlobalBoundaryTwistInsertion.sourceSupport η⊆D) (hDV : D⊆V)
    (hsource : ∀ sg q,q∈D → affine τ ε
      (ActualGlobalBoundaryTwistInsertion.cutPatch
        (ActualGlobalBoundaryTwistInsertion.negativeCutoff η) sg q)∈room.chart.source)
    (sg : Bool) : InsertedDisk (X:=X) where
  beta := ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
  smooth := ActualGlobalBoundaryTwistInsertion.replacement_smooth room hf.1 hη hg hD hKD hDV hsource sg
  rank := ActualGlobalBoundaryTwistInsertion.replacement_rank room hf hη hg hD hKD hDV sg
  interior_target := ActualGlobalBoundaryTwistInsertion.replacement_interior room hsource sg

/-- Every field of the unchanged geometry structure, on the separately produced
plateau neighborhood. All ledger and prescribed-section conclusions are derived. -/
theorem actual_geometry_at_selected_fitting
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (theta : WholeBoundarySection B)
    (hlit : ActualTwistedWholePrescribedSection.LiteralTheta theta)
    (room : NativeRoom A E W F N B) {τ ε η : ℝ} {Ui U : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room Ui τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint Ui (B.beta '' (complexLens \ ActualOriginalDiskIsolation.sourcePatch room.delta)))
    (hUi : Ui⊆U) (h0 : 1/4<τ) (h1 : τ<3/4) (ht : flatTime τ=1/4)
    (hp : 0<deriv flatTime τ) (hη : 0<η) (hD : IsOpen D) (hrect : rectangle⊆D)
    (hKD : ActualGlobalBoundaryTwistInsertion.sourceSupport η⊆D) (hDV : D⊆V)
    (hsource : ∀ sg q,q∈D → affine τ ε
      (ActualGlobalBoundaryTwistInsertion.cutPatch
        (ActualGlobalBoundaryTwistInsertion.negativeCutoff η) sg q)∈room.chart.source)
    (sg : Bool) : Nonempty (RelativeTwistGeometry B
      (replacementDisk room hf hg hη hD hKD hDV hsource sg) theta room τ ε sg U (plateau η D)) := by
  let oldG := replacement_twist_geometry room hf hg hη hD hKD hDV hsource sg
  obtain ⟨I⟩ := inserted_prescribed_data_of_geometry theta hlit room τ ε hf.1 sg _ oldG e he
    (ActualGlobalBoundaryTwistInsertion.replacement_rank room hf hη hg hD hKD hDV sg)
    (ActualGlobalBoundaryTwistInsertion.replacement_interior room hsource sg)
  have hsub : plateau η D⊆V := fun _ hq=>hDV hq.1
  let bt := fun u : unitInterval=>(bottom_bounds room hf u).1
  have hq : (τ,(1/2:ℝ))∈rectangle := ⟨⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩⟩
  exact ⟨{
    tau_left := h0
    tau_right := h1
    tau_flat := ht
    tau_derivative := hp
    fitting := fitting_restrict room (fitting_enlarge room hf hUi)
      (plateau_open η hD) (plateau_rectangle hη hrect) hsub
    old_germ := germ_restrict room hg hsub
    source_mem := actual_source_mem room hf
    new_patch := replacement_patch_plateau room hf.1 hη sg
    outside_germ := fun z hz hout=>replacement_entire_outside_germ room hf hg hη hDV sg hz hout
    boundary_value := oldG.boundary_value
    literal_old := hlit
    new_quotient_continuous := I.whole_continuous
    new_quotient_nonzero := I.whole_nonzero
    bottom_time := bt
    bottom_lift := actual_bottom_lift theta hlit room hf bt
    self_pairs := ActualGlobalPostInsertionLedger.replacement_selfPairs room hf hn hg hdis hη hDV hrect sg
    added_source := actual_source_interior room hf _ hq (by norm_num)
    new_incidence := actual_crossing_old_nonincidence room hf hn h0 h1
    sheet_ledger := actual_crossing_sheet_insert room hf hn hg h0 h1 hη hDV hrect sg
    actual_sheet_coordinates := replacement_sheet_coordinates_plateau room hf hη hDV sg
  }⟩
end Poincare4D.ActualRelativeTwistGeometry
