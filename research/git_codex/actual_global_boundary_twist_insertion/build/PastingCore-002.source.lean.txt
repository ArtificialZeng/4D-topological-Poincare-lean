import ExtensionDomain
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




def replacement (room : NativeRoom A E W F N B) (τ ε η : ℝ)
    (D : Set ActualBoundaryTwistStrip.Plane) (sg : Bool) (z : ℂ) : X :=
  if inverseSource τ ε z∈D then
    room.chart (affine τ ε (cutPatch (negativeCutoff η) sg (inverseSource τ ε z))) else B.beta z

theorem replacement_local (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (sg : Bool) {z : ℂ}
    (hz : inverseSource τ ε z∈D) : replacement room τ ε η D sg z=
      room.chart (affine τ ε (cutPatch (negativeCutoff η) sg (inverseSource τ ε z))) := by
  simp [replacement,hz]

theorem replacement_old (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V)
    (sg : Bool) (z : ℂ) (hz : inverseSource τ ε z∉sourceSupport η) :
    replacement room τ ε η D sg z=B.beta z := by
  by_cases hd : inverseSource τ ε z∈D
  · rw [replacement_local room sg hd,cutPatch_off_support hη sg _ hz]
    have hb := hg.2.1 (hDV hd)
    change room.chart (affine τ ε (straightBaseline (inverseSource τ ε z)))=_ at hb
    change room.chart (affine τ ε (straightBaseline (inverseSource τ ε z)))=B.beta (sourceMap τ ε (inverseSource τ ε z)) at hb
    rw [source_inverse he] at hb; exact hb
  · simp [replacement,hd]

theorem replacement_smooth (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hg : originalGermLaws room τ ε V) (hD : IsOpen D) (hKD : sourceSupport η⊆D) (hDV : D⊆V)
    (hsource : ∀ sg q, q∈D → affine τ ε (cutPatch (negativeCutoff η) sg q)∈room.chart.source)
    (sg : Bool) : ContMDiff IPlane JFour ∞ (replacement room τ ε η D sg) := by
  intro z
  have hi := (inverseSource_smooth τ ε).continuous
  by_cases hd : inverseSource τ ε z∈D
  · have hinner : ContMDiff IPlane sourceModel ∞
        (fun w=>affine τ ε (cutPatch (negativeCutoff η) sg (inverseSource τ ε w))) :=
      ((affine_smooth τ ε).comp ((cutPatch_smooth _ (negativeCutoff_smooth η) sg).comp
        (inverseSource_smooth τ ε))).contMDiff
    have hs := hsource sg _ hd
    have hout := (room.smooth _ hs).contMDiffAt (room.chart.open_source.mem_nhds hs)
    apply (hout.comp z hinner.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [(hD.preimage hi).mem_nhds hd] with w hw
    exact replacement_local room sg hw
  · have hk : inverseSource τ ε z∉sourceSupport η := fun h=>hd (hKD h)
    have hc : IsClosed (sourceSupport η) := (isCompact_Icc.prod isCompact_Icc).isClosed
    apply (B.smooth z).congr_of_eventuallyEq
    filter_upwards [(hc.isOpen_compl.preimage hi).mem_nhds hk] with w hw
    exact replacement_old room he hη hg hDV sg w hw

theorem replacement_rectangle (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hrect : rectangle⊆D) (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) :
    replacement room τ ε η D sg (sourceMap τ ε q)=nativePatch room τ ε sg q := by
  rw [replacement_local room sg (by simpa only [inverse_source he] using hrect hq),inverse_source he,
    cutPatch_positive hη sg q hq.2.1]
  rfl

theorem replacement_germs (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V) (sg : Bool) :
    EqOn (replacement room τ ε η D sg) B.beta
      (sourceMap τ ε '' (D ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) := by
  rintro z ⟨q,hq,rfl⟩
  rw [replacement_local room sg (by simpa only [inverse_source he] using hq.1),inverse_source he]
  rw [cutPatch,patch_germ sg q hq.2,sub_self,smul_zero,add_zero]
  exact hg.2.1 (hDV hq.1)
end Poincare4D.ActualGlobalBoundaryTwistInsertion
