import DerivativeCore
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




theorem actual_insertion_laws (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hη : 0<η) (hD : IsOpen D) (hrect : rectangle⊆D) (hKD : sourceSupport η⊆D) (hDV : D⊆V)
    (hsource : ∀ sg q, q∈D → affine τ ε (cutPatch (negativeCutoff η) sg q)∈room.chart.source) :
    insertionLaws room τ ε η (negativeCutoff η) V D (replacement room τ ε η D) := by
  have he := hf.1
  refine ⟨hη,rfl,negativeCutoff_smooth η,negativeCutoff_bounds η,
    fun v hv=>negativeCutoff_one hη hv,fun v hv=>negativeCutoff_zero hη hv,
    sourceMap_smooth τ ε,inverseSource_smooth τ ε,inverse_source he,source_inverse he,
    hD,hrect,hKD,hDV,(isCompact_Icc.prod isCompact_Icc).image (sourceMap_smooth τ ε).continuous,
    hsource,fun q _ hq=>source_lens_side he q hq,?_⟩
  intro sg
  refine ⟨replacement_smooth room he hη hg hD hKD hDV hsource sg,?_,
    replacement_rectangle room he hη hrect sg,replacement_boundary room he hg hDV sg,
    replacement_germs room he hg hDV sg,?_,replacement_rank room hf hη hg hD hKD hDV sg,
    replacement_interior room hsource sg,replacement_derivative room hf hn hη hD hrect sg⟩
  · rintro z ⟨q,hq,rfl⟩
    exact replacement_local room sg (by rw [inverse_source he]; exact hq)
  · intro z _ hz
    apply replacement_old room he hη hg hDV sg z
    intro h
    exact hz ⟨inverseSource τ ε z,h,source_inverse he z⟩

/-- Genuine global smooth original-data beta replacement by BOTH signs. -/
theorem globalBoundaryTwistInsertionTarget_holds :
    globalBoundaryTwistInsertionTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B U hU hc
  obtain ⟨room,τ,ε,V,h0,h1,ht,hp,hf,hn,hg⟩ := selected_original_room_fitting (B:=B) U hU hc
  obtain ⟨η,hη,D,hD,hrect,hKD,hDV,hsource⟩ := extension_domain room hf
  exact ⟨room,τ,ε,η,negativeCutoff η,V,D,replacement room τ ε η D,h0,h1,ht,hp,hf,hn,hg,
    actual_insertion_laws room hf hn hg hη hD hrect hKD hDV hsource⟩
end Poincare4D.ActualGlobalBoundaryTwistInsertion
