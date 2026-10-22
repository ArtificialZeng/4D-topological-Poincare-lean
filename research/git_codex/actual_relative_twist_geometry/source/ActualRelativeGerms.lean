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



/-- The negative cutoff edge is outside the physical lens. Thus the obstruction
is genuinely the spec's ambient full-V equality, not a failure on the lens. -/
theorem negative_edge_outside_lens {τ ε η : ℝ} (he : 0<ε) (hη : 0<η) :
    sourcePoint τ ε (τ,-η)∉complexLens := by
  intro hz
  have hv := ActualGlobalBoundaryTwistInsertion.source_lens_side he (τ,-η) hz
  dsimp only [Prod.snd] at hv
  linarith

/-- The entire requested unchanged complement lies outside the actual C4
support, including all three gluing sides. This is stronger than an EqOn
statement merely restricted to the closed lens. -/
theorem outside_relative_in_unchanged {τ ε η : ℝ} (he : 0<ε)
    {z : ℂ} (hz : z∈complexLens) (hout : z∉relativePatchInterior τ ε) :
    z∈ActualInsertedPrescribedInteger.unchangedSet τ ε η := by
  intro hs
  let q := ActualGlobalBoundaryTwistInsertion.inverseSource τ ε z
  have hsource : sourcePoint τ ε q=z :=
    ActualGlobalBoundaryTwistInsertion.source_inverse he z
  have hqL : planeCoordinates (ActualGlobalBoundaryTwistInsertion.sourceMap τ ε q)∈lens := by
    change planeCoordinates (sourcePoint τ ε q)∈lens
    rw [hsource]
    exact hz
  have hv := ActualGlobalBoundaryTwistInsertion.source_lens_side he q hqL
  apply hout
  refine ⟨q,?_,hsource⟩
  exact ⟨by linarith [hs.1.1],by linarith [hs.1.2],hv,by linarith [hs.2.2]⟩

/-- Actual ambient old germ on the ENTIRE original relative complement. -/
theorem replacement_entire_outside_germ
    (room : NativeRoom A E W F N B) {τ ε η : ℝ} {U : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hg : originalGermLaws room τ ε V) (hη : 0<η) (hDV : D⊆V) (sg : Bool)
    {z : ℂ} (hz : z∈complexLens) (hout : z∉relativePatchInterior τ ε) :
    ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg =ᶠ[𝓝 z] B.beta := by
  have hm := outside_relative_in_unchanged (η:=η) hf.1 hz hout
  filter_upwards [(ActualInsertedPrescribedInteger.unchangedSet_open τ ε η).mem_nhds hm] with w hw
  exact ActualInsertedPrescribedInteger.unchanged_open_formula room hf.1 hη hg hDV sg hw

/-- The actual patch formula holds on the fitting domain's nonnegative part.
This theorem does not replace or weaken the frozen full-V primary target. -/
theorem replacement_patch_nonnegative
    (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η) (sg : Bool) :
    EqOn (fun q=>ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
      (sourcePoint τ ε q)) (nativePatch room τ ε sg) (D ∩ {q | 0≤q.2}) := by
  intro q hq
  change ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
    (sourcePoint τ ε q)=nativePatch room τ ε sg q
  rw [ActualGlobalBoundaryTwistInsertion.replacement_local room (τ:=τ) (ε:=ε)
    (η:=η) (D:=D) sg (z:=sourcePoint τ ε q)
    (by change ActualGlobalBoundaryTwistInsertion.inverseSource τ ε
          (ActualGlobalBoundaryTwistInsertion.sourceMap τ ε q)∈D
        rw [ActualGlobalBoundaryTwistInsertion.inverse_source he]
        exact hq.1)]
  have hi : ActualGlobalBoundaryTwistInsertion.inverseSource τ ε (sourcePoint τ ε q)=q :=
    ActualGlobalBoundaryTwistInsertion.inverse_source he q
  rw [hi,ActualGlobalBoundaryTwistInsertion.cutPatch_positive hη sg q hq.2]
  rfl

/-- Actual chart inverse gives the requested sheet coordinates wherever the
literal replacement is the uncut patch. No chart inverse outside its source. -/
theorem replacement_sheet_coordinates_nonnegative
    (room : NativeRoom A E W F N B) {τ ε η : ℝ} {U : Set X}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hη : 0<η) (hDV : D⊆V) (sg : Bool)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈D ∩ {q | 0≤q.2}) :
    ((room.chart.symm (ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
      (sourcePoint τ ε q))) 2,
     (room.chart.symm (ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
      (sourcePoint τ ε q))) 3)=(ε*(patch sg q) 2,ε*(patch sg q) 3) := by
  have hp := replacement_patch_nonnegative room (τ:=τ) hf.1 hη sg hq
  change ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg
    (sourcePoint τ ε q)=nativePatch room τ ε sg q at hp
  rw [hp]
  change ((room.chart.symm (room.chart (affine τ ε (patch sg q)))) 2,
      (room.chart.symm (room.chart (affine τ ε (patch sg q)))) 3)=_
  rw [room.chart.left_inv ((hf.2.2.2.2.1 q (hDV hq.1)).2 sg)]
  rfl
end Poincare4D.ActualRelativeTwistGeometry
